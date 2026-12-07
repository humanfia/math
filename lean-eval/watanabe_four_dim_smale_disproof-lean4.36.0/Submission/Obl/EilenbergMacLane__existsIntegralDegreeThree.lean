import Submission.Lib.PrincipalDelooping
import Submission.Obl.Frames__sixthHomotopyViaSpinCover.Homotopy

namespace Submission.Obl.EilenbergMacLane__existsIntegralDegreeThree
namespace CircleFunctions
open Set Topology MeasureTheory Filter Submission.Lib.PrincipalDelooping
open scoped unitInterval ENNReal
noncomputable section

/-- The chord metric is translation invariant on the circle. -/
local instance : NormedAddCommGroup (Additive Circle) where
  toMetricSpace := inferInstanceAs (MetricSpace Circle)
  norm x := dist (1 : Circle) x.toMul
  dist_eq x y := by
    change dist (x.toMul:ℂ) (y.toMul:ℂ) = dist (1:ℂ) ((x.toMul:ℂ)⁻¹ * (y.toMul:ℂ))
    rw [dist_eq_norm, dist_eq_norm, ← inv_mul_cancel₀ (Circle.coe_ne_zero x.toMul), ← mul_sub, norm_mul]
    simp

private abbrev μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

local instance : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩

private abbrev E := Lp (Additive Circle) 1 μ
private abbrev constants : AddSubgroup E := (Lp.const 1 μ).range
private abbrev B := E ⧸ constants

private theorem continuous_constLp : Continuous (Lp.const (E := Additive Circle) 1 μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub,
    Lp.norm_const' _ _ _ one_ne_zero ENNReal.one_ne_top]
  simp [MeasureTheory.measureReal_def]

local instance : MulAction Circle E where
  smul g f := Lp.const 1 μ (Additive.ofMul g) + f
  one_smul f := by change Lp.const 1 μ 0 + f = f; simp
  mul_smul g h f := by
    change Lp.const 1 μ (Additive.ofMul g + Additive.ofMul h) + f = _
    rw [map_add, add_assoc]
    rfl

local instance : ContinuousSMul Circle E where
  continuous_smul := (continuous_constLp.comp continuous_fst).add continuous_snd

/-- Subtracting one makes the unit-circle embedding a pointed Lipschitz map. -/
private def offset (g : Additive Circle) : ℂ := (g.toMul:ℂ) - 1

private theorem offset_lipschitz : LipschitzWith 1 offset := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist ((x.toMul:ℂ) - 1) ((y.toMul:ℂ) - 1) ≤ (1:ℝ) * dist (x.toMul:ℂ) (y.toMul:ℂ)
  simp

private theorem offset_zero : offset 0 = 0 := sub_self _

private def embed (f : E) : Lp ℂ 1 μ := offset_lipschitz.compLp offset_zero f + Lp.const 1 μ 1

private theorem continuous_embed : Continuous embed :=
  (offset_lipschitz.continuous_compLp offset_zero).add continuous_const

private theorem embed_ae (f : E) : embed f =ᵐ[μ] (fun x ↦ ((f x).toMul:ℂ)) := by
  filter_upwards [Lp.coeFn_add (offset_lipschitz.compLp offset_zero f) (Lp.const 1 μ (1:ℂ)),
    offset_lipschitz.coeFn_compLp offset_zero f, Lp.coeFn_const (p := 1) (μ := μ) (c := (1:ℂ))]
    with x h₁ h₂ h₃
  change (offset_lipschitz.compLp offset_zero f + Lp.const 1 μ (1:ℂ)) x = _
  rw [h₁, Pi.add_apply, h₂, h₃]
  simp [offset]

private def mean (f : E) : ℂ := ∫ x, embed f x ∂μ

private theorem continuous_mean : Continuous mean := continuous_integral.comp continuous_embed

private theorem mean_zero : mean 0 = 1 := by
  calc
    mean 0 = ∫ _ : ℝ, (1:ℂ) ∂μ := integral_congr_ae <| by
      filter_upwards [embed_ae 0, Lp.coeFn_zero (Additive Circle) 1 μ] with x hx hz
      rw [hx, hz]
      rfl
    _ = 1 := by simp

private theorem mean_smul (g : Circle) (f : E) : mean (g • f) = (g:ℂ) * mean f := by
  calc
    mean (g • f) = ∫ x, (g:ℂ) * embed f x ∂μ := integral_congr_ae <| by
      filter_upwards [embed_ae (g • f), embed_ae f,
        Lp.coeFn_add (Lp.const 1 μ (Additive.ofMul g)) f,
        Lp.coeFn_const (p := 1) (μ := μ) (c := Additive.ofMul g)] with x h₁ h₂ h₃ h₄
      rw [h₁, h₂]
      change (((Lp.const 1 μ (Additive.ofMul g) + f) x).toMul:ℂ) = _
      rw [h₃, Pi.add_apply, h₄]
      rfl
    _ = _ := integral_const_mul _ _

private def phase (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [hz])⟩

private theorem continuousAt_phase {z : ℂ} (hz : z ≠ 0) : ContinuousAt phase z := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have h : ContinuousAt (fun w : ℂ ↦ w / (‖w‖:ℂ)) z :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt (by simpa)
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  change (phase w : ℂ) = _
  simp [phase, hw]

private theorem phase_mul (g : Circle) {z : ℂ} (hz : z ≠ 0) :
    phase ((g:ℂ)*z) = g * phase z := by
  apply Circle.ext
  rw [Circle.coe_mul]
  simp [phase, hz, Circle.coe_ne_zero, mul_div_assoc]

private def chart (e : E) : ActionChart Circle E where
  dom := {f | mean (f-e) ≠ 0}
  isOpen_dom := isOpen_ne.preimage (continuous_mean.comp (continuous_id.sub continuous_const))
  invariant g f hf := by
    change mean (g • f - e) ≠ 0
    have he : g • f - e = g • (f-e) := by change _ + f - e = _ + (f-e); abel
    rw [he, mean_smul]
    exact mul_ne_zero g.coe_ne_zero hf
  coord f := phase (mean (f-e))
  continuousOn := fun f hf ↦ ((continuousAt_phase hf).comp
    (f := fun y : E ↦ mean (y-e))
    (continuous_mean.comp (continuous_id.sub continuous_const)).continuousAt).continuousWithinAt
  equivariant g f hf := by
    have he : g • f - e = g • (f-e) := by change _ + f - e = _ + (f-e); abel
    rw [he, mean_smul, phase_mul g hf]

private def projection : C(E,B) :=
  ⟨QuotientAddGroup.mk, QuotientAddGroup.isOpenQuotientMap_mk.continuous⟩

private def bundle : Principal Circle projection :=
  principalOfCharts projection QuotientAddGroup.isOpenQuotientMap_mk (by
    intro f h
    change (QuotientAddGroup.mk f : B) = QuotientAddGroup.mk h ↔ _
    rw [QuotientAddGroup.eq_iff_sub_mem]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨g.toMul, eq_sub_iff_add_eq.mp hg⟩
    · rintro ⟨g,rfl⟩
      exact ⟨Additive.ofMul g, by change _ = (_ + h) - h; abel⟩) (fun f ↦
    ⟨chart f, by change mean (f-f) ≠ 0; simp [mean_zero]⟩)

/-- Keep the part of a function to the right of the moving cut. -/
private def trunc (t : I) (f : E) : E :=
  ((Lp.memLp f).indicator (measurableSet_Ioi (a := (t:ℝ))).nullMeasurableSet).toLp _

private theorem trunc_ae (t : I) (f : E) : trunc t f =ᵐ[μ] (Ioi (t:ℝ)).indicator f :=
  MemLp.coeFn_toLp _

private theorem edist_bound (x y : Additive Circle) : edist x y ≤ (2:ℝ≥0∞) := by
  calc
    _ ≤ edist (x.toMul:ℂ) 0 + edist 0 (y.toMul:ℂ) := edist_triangle _ _ _
    _ = 2 := by simp [edist_zero_left, edist_zero_right]; norm_num

private theorem trunc_lipschitz (t : I) : LipschitzWith 1 (trunc t) := by
  intro f h
  rw [ENNReal.coe_one, one_mul, L1.edist_def, L1.edist_def]
  apply lintegral_mono_ae
  filter_upwards [trunc_ae t f, trunc_ae t h] with x hf hh
  rw [hf, hh]
  by_cases hx : x ∈ Ioi (t:ℝ) <;> simp [hx]

private theorem edist_trunc_le (u v : I) (huv : u ≤ v) (f : E) :
    edist (trunc u f) (trunc v f) ≤ 2 * ENNReal.ofReal ((v:ℝ) - (u:ℝ)) := by
  rw [L1.edist_def]
  calc
    _ ≤ ∫⁻ x, (Ioc (u:ℝ) (v:ℝ)).indicator (fun _ ↦ (2:ℝ≥0∞)) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [trunc_ae u f, trunc_ae v f] with x hu hv
      rw [hu,hv]
      by_cases hx : (u:ℝ) < x
      · by_cases hy : (v:ℝ) < x
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
            Set.indicator_of_notMem (s := Ioc (u:ℝ) (v:ℝ)) (fun h ↦ (not_le_of_gt hy) h.2)]
          exact le_of_eq (edist_self ((f x).toMul : ℂ))
        · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy,
            Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx,le_of_not_gt hy⟩)]
          exact edist_bound (f x) 0
      · have hy : ¬ (v:ℝ) < x := fun h ↦ hx (lt_of_le_of_lt huv h)
        simp [Set.indicator, Set.mem_Ioi, Set.mem_Ioc, hx, hy]
    _ = 2 * μ (Ioc (u:ℝ) (v:ℝ)) := by simp [lintegral_indicator measurableSet_Ioc]
    _ ≤ 2 * ENNReal.ofReal ((v:ℝ) - (u:ℝ)) := by
      gcongr
      exact (Measure.restrict_le_self _).trans_eq Real.volume_Ioc

private theorem trunc_time_lipschitz (f : E) : LipschitzWith 2 (fun t ↦ trunc t f) := by
  intro u v
  change edist (trunc u f) (trunc v f) ≤ 2 * edist (u:ℝ) (v:ℝ)
  rw [edist_dist (u:ℝ) (v:ℝ), Real.dist_eq]
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (show (u:ℝ) ≤ (v:ℝ) from h)), neg_sub]
    exact edist_trunc_le u v h f
  · rw [abs_of_nonneg (sub_nonneg.mpr (show (v:ℝ) ≤ (u:ℝ) from h)), edist_comm]
    exact edist_trunc_le v u h f

local instance : ContractibleSpace E := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨0, ⟨{
    toFun := fun z ↦ trunc z.1 z.2
    continuous_toFun := (LipschitzWith.uncurry trunc_time_lipschitz trunc_lipschitz).continuous
    map_zero_left := fun f ↦ ?_
    map_one_left := fun f ↦ ?_ }⟩⟩
  · apply Lp.ext
    filter_upwards [trunc_ae 0 f, ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := 0) (b := 1))] with x hx hI
    change trunc 0 f x = (Ioi (0:ℝ)).indicator f x at hx
    exact hx.trans (Set.indicator_of_mem hI.1 _)
  · apply Lp.ext
    filter_upwards [trunc_ae 1 f, Lp.coeFn_zero (Additive Circle) 1 μ,
      ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := 0) (b := 1))] with x hx hz hI
    change trunc 1 f x = (Ioi (1:ℝ)).indicator f x at hx
    exact (hx.trans (Set.indicator_of_notMem (not_lt.mpr hI.2) _)).trans hz.symm

private def circlePiOne : π_ 1 Circle 1 ≃* Multiplicative ℤ :=
  let e := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm
  (Submission.Obl.Frames__sixthHomotopyViaSpinCover.piHomeomorph
    (N := Fin 1) e (x := (1:Circle)) rfl).trans
    (HomotopyGroup.pi1MulEquivFundamentalGroup.trans (AddCircle.windingNumberIso (e 1)))

private theorem circlePiHigher (n : ℕ) (hn : 2 ≤ n) : Subsingleton (π_ n Circle 1) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have := subsingleton_pi_contractible n (0:ℝ)
  exact (Submission.Obl.Frames__sixthHomotopyViaSpinCover.piCover
    (N := Fin n) Circle.exp Circle.isCoveringMap_exp Circle.exp_zero).symm.injective.subsingleton

/-- Deloop the circle twice, first inside the abelian group of measurable circle functions. -/
theorem exists_integral_degree_three :
    ∃ (Y : TopCat.{0}) (b : Y), SimplyConnectedSpace Y ∧
      Nonempty (π_ 3 Y b ≃* Multiplicative ℤ) ∧
      ∀ i : ℕ, 2 ≤ i → i ≠ 3 → Subsingleton (π_ i Y b) := by
  have : SimplyConnectedSpace B := bundle.simplyConnected_base
  have : PathConnectedSpace (Multiplicative B) := inferInstanceAs (PathConnectedSpace B)
  obtain ⟨Y,b,hY,shift⟩ := Classifying.exists_delooping (Multiplicative B)
  refine ⟨Y,b,hY, ⟨(shift 2).some.trans ((bundle.piSucc 0 1).trans circlePiOne)⟩, ?_⟩
  intro i hi he
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  cases i with
  | zero =>
    have : Subsingleton (π_ 1 B (projection 0)) :=
      HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
    have : Subsingleton (π_ 1 (Multiplicative B) 1) := ‹Subsingleton (π_ 1 B (projection 0))›
    exact (shift 1).some.injective.subsingleton
  | succ k =>
    have hk : 2 ≤ k+1 := by omega
    have := circlePiHigher (k+1) hk
    have : Subsingleton (π_ (k+2) (Multiplicative B) 1) :=
      (bundle.piSucc 0 (k+1)).injective.subsingleton
    rw [show 2 + (k+1) = (k+2)+1 by omega]
    exact (shift (k+2)).some.injective.subsingleton

end
end CircleFunctions
end Submission.Obl.EilenbergMacLane__existsIntegralDegreeThree


theorem Submission.EilenbergMacLane.existsIntegralDegreeThree :
    ∃ (B : TopCat.{0}) (y : B), SimplyConnectedSpace B ∧
      Nonempty ((HomotopyGroup.Pi 3 B y) ≃* Multiplicative ℤ) ∧
      (∀ i : ℕ, 2 ≤ i → i ≠ 3 → Subsingleton (HomotopyGroup.Pi i B y)) :=
  Submission.Obl.EilenbergMacLane__existsIntegralDegreeThree.CircleFunctions.exists_integral_degree_three
