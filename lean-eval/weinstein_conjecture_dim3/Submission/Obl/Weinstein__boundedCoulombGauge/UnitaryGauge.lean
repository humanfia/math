-- Adapted from this LOT tree, o020/x0036 at 2177ad6, UnitaryGauge.lean and Curvature.lean.
import Submission.Obl.Weinstein__boundedCoulombGauge.Periods
import Submission.Lib.GaugePatching
import Submission.Obl.Weinstein__smallCurvaturePrimitive.Refinement

/-! # Small primitives in a unitary gauge orbit

The blend of local gauges can have large periods. Rounding the compatible
chart constants in their integral kernel ensures that the exponentials of the
blends agree. The price in the bound for the primitive is an additive constant
depending only on the cover.
-/

namespace Submission.Obl.Weinstein__boundedCoulombGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.GaugePatching Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Filter Metric
open scoped Topology ContDiff Manifold

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private theorem chart_derivative_bound {ι : Type*} [Finite ι] (c : BoxCover I M)
    (f : ι → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (i : Fin c.size) j x, x ∈ box →
      ‖fderiv ℝ (f j ∘ c.chart i) x‖ ≤ A := by
  let G (q : Fin c.size × ι) := fderiv ℝ (f q.2 ∘ c.chart q.1)
  have hc (q : Fin c.size × ι) : ContinuousOn (G q) (closedBall 0 2) := by
    intro x hx
    have h := (hf q.2 (c.chart q.1 x)).comp x (c.smooth q.1 x hx).2.1
    exact ((contMDiffAt_iff_contDiffAt.mp h).continuousAt_fderiv (by simp)).continuousWithinAt
  choose K hK using fun q ↦ (isCompact_closedBall _ _).exists_bound_of_continuousOn (hc q)
  obtain ⟨A, hA⟩ := Finite.bddAbove_range K
  exact ⟨max 0 A, le_max_left .., fun i j x hx ↦
    ((hK (i,j) x (box_in_double hx)).trans (hA (mem_range_self _))).trans (le_max_right ..)⟩

/-- Local real logarithms of a single global gauge relating two potentials. -/
def UnitaryGauge (P Q : OneForm I (M := M)) (z : M → ℂ) : Prop :=
  ∀ x, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
    ∀ᶠ y in 𝓝 x, z y = Complex.exp ((f y : ℂ)*Complex.I) ∧
      Q y = P y - df I f y

omit [IsManifold I ∞ M] in
private theorem exp_blend_agrees {κ ι : Type*} [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι I M univ) (f : ι → M → ℝ) (n : κ → ι → ℤ)
    (k l : κ) (x : M)
    (h : ∀ i j, ρ i x ≠ 0 → ρ j x ≠ 0 → n k i - n k j = n l i - n l j) :
    let G := fun p ↦ blendGauge ρ f (fun i ↦ 2*Real.pi*(n p i : ℝ))
    Complex.exp ((G k x : ℂ)*Complex.I) = Complex.exp ((G l x : ℂ)*Complex.I) := by
  classical
  dsimp only
  have hone : ∑ i, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  obtain ⟨j,hj⟩ : ∃ j, ρ j x ≠ 0 := by
    by_contra! hz
    simp [hz] at hone
  let m := n l j - n k j
  let G := fun p ↦ blendGauge ρ f (fun i ↦ 2*Real.pi*(n p i : ℝ))
  have hG : G k x - G l x = 2*Real.pi*(m : ℝ) := by
    change (∑ i, ρ i x * (f i x - _)) - (∑ i, ρ i x * (f i x - _)) = _
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i, ρ i x * (2*Real.pi*(m : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : ρ i x = 0
        · simp [hi]
        have he : n l i - n k i = m := by
          have := h i j hi hj
          dsimp [m]
          omega
        rw [← he, Int.cast_sub]
        ring
      _ = _ := by rw [← Finset.sum_mul,hone,one_mul]
  change Complex.exp ((G k x : ℂ)*Complex.I) = Complex.exp ((G l x : ℂ)*Complex.I)
  have hc : ((G k x : ℂ)*Complex.I) =
      (G l x : ℂ)*Complex.I + (m : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by
    rw [show G k x = G l x + 2*Real.pi*(m:ℝ) by linarith only [hG]]
    push_cast
    ring
  rw [hc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [CompactSpace M] [I.Boundaryless] in
/-- In each convex subchart one set of constants describes all the transition
functions up to twice the uniform bound on the local gauge residuals. -/
private theorem patch_values (c : BoxCover I M) (ρ : SmoothPartitionOfUnity (Fin c.size) I M univ)
    (k : Patch c ρ) (P : OneForm I (M := M)) (f : Fin c.size → M → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (f i) (region c i))
    {A : ℝ} (hA : 0 ≤ A)
    (hdf : ∀ i j p, p ∈ box → c.chart j p ∈ region c i →
      ‖pullOne I (c.chart j) P p - fderiv ℝ (f i ∘ c.chart j) p‖ ≤ A) :
    let y := c.chart k.idx k.center
    ∀ x ∈ k.U, ∀ i ∈ k.active, ∀ j ∈ k.active,
      |(f i x - f j x) - (f i y - f j y)| ≤ 2*A := by
  dsimp only
  rintro _ ⟨p,hp,rfl⟩
  intro i hi j hj
  let e := c.chart k.idx
  let s := ball k.center k.radius
  have hs (m) (hm : m ∈ k.active) (w : BoxSpace) (hw : w ∈ s) :
      DifferentiableAt ℝ (f m ∘ e) w :=
    (((hf m).contMDiffAt ((region_open c m).mem_nhds (k.valid m hm hw))).comp w
      (c.smooth k.idx w (box_in_double (k.inside hw))).2.1).contDiffAt.differentiableAt (by simp)
  let d := fun w ↦ (f i ∘ e) w - (f j ∘ e) w
  have hd (w) (hw : w ∈ s) : ‖fderiv ℝ d w‖ ≤ A+A := by
    rw [show fderiv ℝ d w = _ from fderiv_fun_sub (hs i hi w hw) (hs j hj w hw)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (pullOne I e P w) _).trans
      (add_le_add ((norm_sub_rev ..).le.trans (hdf i _ _ (k.inside hw) (k.valid i hi hw)))
        (hdf j _ _ (k.inside hw) (k.valid j hj hw)))
  have hm := (convex_ball k.center k.radius).norm_image_sub_le_of_norm_fderiv_le (f := d)
    (fun w hw ↦ (hs i hi w hw).sub (hs j hj w hw)) hd (mem_ball_self k.pos) hp
  have hdist : ‖p-k.center‖ ≤ 1 := ((mem_ball_iff_norm.mp hp).le.trans k.le_one)
  exact hm.trans ((mul_le_of_le_one_right (add_nonneg hA hA) hdist).trans_eq (two_mul A).symm)

/-- Every primitive has a representative in its actual unitary gauge orbit
with the chart bound from the curvature interpolation estimate, up to an
additive cover constant accounting for holonomy. -/
theorem exists_bounded_unitary_gauge (c : BoxCover I M) :
    ∃ C > (0:ℝ), ∀ (P : OneForm I (M := M)) (F : TwoForm I (M := M))
      (B J : ℝ), 0 < B → 0 < J → IsExteriorDerivative I P F → CurvatureBounds I c F B J →
      ∃ (Q : OneForm I (M := M)) (z : M → ℂ), UnitaryGauge P Q z ∧
        IsExteriorDerivative I Q F ∧ PrimitiveBound I c Q (C*(1+B^(2/3:ℝ)*J^(1/3:ℝ))) := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (region c) (region_open c) (fun x _ ↦ mem_iUnion.mpr (c.covers x))
  obtain ⟨t, hcover⟩ := finite_patches c ρ hρ
  let U (k : ↥t) := k.val.U
  let act (k : ↥t) := (k.val.active : Set (Fin c.size))
  let overlap (k l : ↥t) (i j : Fin c.size) : Prop :=
    (U k ∩ U l).Nonempty ∧ i ∈ act k ∩ act l ∧ j ∈ act k ∩ act l
  obtain ⟨K,hK,hcorrect⟩ := correct_patch_constants U act
  obtain ⟨R,hR,hperiod⟩ := compatible_periods overlap
  obtain ⟨H₀,hH,hpart⟩ := chart_derivative_bound c (fun i ↦ (ρ i : M → ℝ)) (fun i ↦ (ρ i).contMDiff)
  obtain ⟨T,hT,hcross⟩ := cross_chart_residual c
  obtain ⟨S,hS,hrad⟩ := exists_chart_gauges c
  let N := (c.size : ℝ)
  let C₁ := T*S + N*H₀*(2*K*(T*S))
  let C₀ := N*H₀*(2*R)
  refine ⟨1+C₀+C₁, by dsimp [C₀,C₁,N]; positivity, ?_⟩
  intro P F B J hB hJ hd hF
  let V := B^(2/3:ℝ)*J^(1/3:ℝ)
  let A := T*S*V
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨f,hf,hres⟩ := hrad P F B J hB hJ hd hF
  have hdf := hcross P f _ hf hres
  have hdf' : ∀ i j p, p ∈ box → c.chart j p ∈ region c i →
      ‖pullOne I (c.chart j) P p - fderiv ℝ (f i ∘ c.chart j) p‖ ≤ A := by
    simpa only [A,V,mul_assoc] using hdf
  let a (k : ↥t) (i : Fin c.size) := f i (c.chart k.val.idx k.val.center)
  obtain ⟨b,hcompat,hb⟩ := hcorrect f a (2*A) (by positivity)
    (fun k ↦ patch_values c ρ k.val P f hf hA hdf')
  obtain ⟨n,hn,hr⟩ := hperiod b (fun k l i j h ↦ hcompat k l h.1 i h.2.1 j h.2.2)
  let q (k : ↥t) (i : Fin c.size) := 2*Real.pi*(n k i : ℝ)
  have hq k l i j (h : overlap k l i j) : q k i-q k j = q l i-q l j := by
    have he := congrArg (fun z : ℤ ↦ (z:ℝ)) (hn k l i j h)
    simpa only [q, ← mul_sub, Int.cast_sub] using congrArg (2*Real.pi*·) he
  let G k := blendGauge ρ f (q k)
  have hfAt i {y} (hy : y ∈ region c i) := (hf i).contMDiffAt ((region_open c i).mem_nhds hy)
  have hact k x (hx : x ∈ U k) i (hi : ρ i x ≠ 0) : i ∈ act k :=
    k.val.active_of_ne_zero x hx i hi
  have hG k : ContMDiff I 𝓘(ℝ) ∞ (G k) :=
    blendGauge_smooth ρ f (fun i _ hx ↦ hfAt i (hρ i hx)) _
  have hdiff := blendGauge_differential_eq U (fun k ↦ k.val.open_U) act ρ hact f
    (fun i _ hx ↦ hfAt i (hρ i hx)) q (fun k l hkl i hi j hj ↦ hq k l i j ⟨hkl,hi,hj⟩)
  obtain ⟨Q,hQF,hQ⟩ := exists_primitive_of_compatible_gauges U (fun k ↦ k.val.open_U)
    hcover hd G hG hdiff
  let idx (x : M) := (hcover x).choose
  have hidx (x : M) : x ∈ U (idx x) := (hcover x).choose_spec
  let z (x : M) := Complex.exp ((G (idx x) x : ℂ)*Complex.I)
  have hz (k : ↥t) (x : M) (hx : x ∈ U k) : z x = Complex.exp ((G k x : ℂ)*Complex.I) :=
    exp_blend_agrees ρ f n _ _ x (fun i j hi hj ↦ hn _ _ _ _
      ⟨⟨x,hidx x,hx⟩,⟨hact _ _ (hidx x) _ hi,hact _ _ hx _ hi⟩,
        ⟨hact _ _ (hidx x) _ hj,hact _ _ hx _ hj⟩⟩)
  refine ⟨Q,z,fun x ↦ ⟨G (idx x),hG _,?_⟩,hQF,?_⟩
  · filter_upwards [(idx x).val.open_U.mem_nhds (hidx x)] with y hy
    exact ⟨hz _ _ hy,hQ _ _ hy⟩
  intro j p hp
  let x := c.chart j p
  let k := idx x
  have hx := hidx x
  have he := (c.smooth j p (box_in_double hp)).2.1
  have hin : ∀ᶠ w in 𝓝 p, ∀ i ∉ k.val.active, ρ i (c.chart j w) = 0 := by
    filter_upwards [he.continuousAt (k.val.open_U.mem_nhds hx)] with w hw i hi
    exact not_ne_iff.mp fun hh ↦ hi (hact k _ hw i hh)
  have hbound (i) (hi : i ∈ k.val.active) (l) (hl : l ∈ k.val.active) :
      |(f i x - q k i) - (f l x - q k l)| ≤ K*(2*A)+2*R := by
    have h₁ := abs_le.mp (hb k x hx i hi l hl)
    have h₂ := abs_le.mp (hr k i)
    have h₃ := abs_le.mp (hr k l)
    change |(f i x - 2*Real.pi*(n k i:ℝ)) - (f l x - 2*Real.pi*(n k l:ℝ))| ≤ _
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  have hest := blendGauge_probe_bound ρ f (q k) (c.chart j) p he k.val.active hin
    (fun i hi ↦ hfAt i (k.val.domain i hi hx)) (pullOne I (c.chart j) P p)
    (fun i hi ↦ hdf' i j p hp (k.val.domain i hi hx)) hbound (fun i _ ↦ hpart j i p hp)
  have hident : pullOne I (c.chart j) Q p =
      pullOne I (c.chart j) P p - pullOne I (c.chart j) (mfderiv I 𝓘(ℝ) (G k)) p := by
    unfold pullOne
    rw [hQ k _ hx]
    rfl
  have hncard : (k.val.active.card : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast (Finset.card_le_univ k.val.active).trans_eq (Fintype.card_fin _)
  change ‖pullOne I (c.chart j) Q p‖ ≤ _
  rw [hident,pullOne_differential he (hG k _)]
  refine hest.trans ?_
  calc
    _ ≤ A + N*((K*(2*A)+2*R)*H₀) := by gcongr
    _ = C₀+C₁*V := by dsimp [A,C₀,C₁]; ring
    _ ≤ (1+C₀+C₁)*(1+V) := by
      have h₀ : 0 ≤ C₀ := by dsimp [C₀,N]; positivity
      have h₁ : 0 ≤ C₁ := by dsimp [C₁,N]; positivity
      nlinarith only [h₁,hV,mul_nonneg h₀ hV]

end
end Submission.Obl.Weinstein__boundedCoulombGauge
