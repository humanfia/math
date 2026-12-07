-- Adapted from this LOT tree, o060 at f6e9829, CofinalGaugeIndex.lean.
-- Adapted from this LOT tree, o058/x0147 at 45f5aa8, CofinalGaugeIndex.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeCoordinateBounds
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeCutoffSpace
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeCutoffComparison
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.FormStability

/-! Equality of the full reference-window index and the phase-reduced
spatial index, up to the scalar gauge dimension. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Module Set Filter GaugeInertia
open scoped Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D : Reference V)

private theorem component_le {x v : V} (he : ⟪x,v⟫ = ‖v‖ ^ 2) : ‖v‖ ≤ ‖x‖ := by
  by_cases hv : v = 0
  · simpa only [hv,norm_zero] using norm_nonneg x
  have h := real_inner_le_norm x v
  rw [he,pow_two] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hv)

private theorem scalar_perp {S : End ℝ V} (hs : S.IsSymmetric) {a b : V}
    (ha : S a = 0) (hb : S b = b) : ⟪a,b⟫ = 0 := by
  calc
    _ = ⟪a,S b⟫ := congrArg (fun t => ⟪a,t⟫) hb.symm
    _ = ⟪S a,b⟫ := (hs _ _).symm
    _ = 0 := by rw [ha,inner_zero_left]

private theorem components (A S : End ℝ V) (hs : S.IsSymmetric)
    (orth : ∀ v, S (D.op (S v)) = 0) (n : ℕ)
    {c z f : V} (hc : c ∈ spatialSpace D S n) (hz : z ∈ scalarSpace D S n)
    (hf : f ∈ scalarSpace D S n) (mix : S (A f-D.op f) = 0 ∧ S (D.op (A f-D.op f)) = 0) :
    let x := (space D n).starProjection (c+z+A f)
    ‖z‖ ≤ ‖x‖ ∧ ‖D.op f‖ ≤ ‖x‖ := by
  let P := (space D n).starProjection
  have sc := ((mem_spatialSpace D S n _).mp hc).2
  obtain ⟨zw,sz⟩ := (mem_scalarSpace D S n _).mp hz
  obtain ⟨fw,sf⟩ := (mem_scalarSpace D S n _).mp hf
  have sd : S (D.op f) = 0 := by simpa only [sf] using orth f
  have sa : S (A f) = 0 := by
    have low := mix.1
    rwa [map_sub,sd,sub_zero] at low
  have dc : ⟪c,D.op f⟫ = 0 := (D.symmetric c f).symm.trans (scalar_perp hs sc.2 sf)
  have dz : ⟪z,D.op f⟫ = 0 := (real_inner_comm _ _).trans (scalar_perp hs sd sz)
  have dm : ⟪A f-D.op f,D.op f⟫ = 0 :=
    (D.symmetric _ _).symm.trans (scalar_perp hs mix.2 sf)
  rw [inner_sub_left,sub_eq_zero,real_inner_self_eq_norm_sq] at dm
  have projected (v : V) (hv : v ∈ space D n) : ⟪P (c+z+A f),v⟫ = ⟪c+z+A f,v⟫ := by
    rw [(space D n).inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hv]
  constructor
  · apply component_le
    rw [projected _ zw,inner_add_left,inner_add_left,scalar_perp hs sc.1 sz,scalar_perp hs sa sz,
      real_inner_self_eq_norm_sq,zero_add,add_zero]
  · apply component_le
    rw [projected _ (preserves_band _ _ fw),inner_add_left,inner_add_left,dc,dz,dm,zero_add,zero_add]

/-- The projected coefficient map has no redundancy, including for the
constant scalar parameter. -/
private theorem coordinate_injective (A S : End ℝ V) (ψ : V) (n : ℕ) (L : ℝ)
    (chart : ∀ c : transverseSpace D S ψ n, ∀ f z : scalarSpace D S n,
      let x := (space D n).starProjection ((c:V)+z+A f)
      ‖(c:V)+z‖ + ‖x‖ + ‖(f:V)‖ + ‖D.op f‖ ≤ L*‖x‖) :
    Function.Injective ((space D n).orthogonalProjectionOnto.toLinearMap.comp
      (adaptedLift A (transverseSpace D S ψ n) (scalarSpace D S n))) := by
  let C := transverseSpace D S ψ n
  let Z := scalarSpace D S n
  let F := (space D n).orthogonalProjectionOnto.toLinearMap.comp (adaptedLift A C Z)
  have kernel (w : C × Z × Z) (hw : F w = 0) : w = 0 := by
    obtain ⟨c,f,z⟩ := w
    have x₀ := congrArg (fun t : space D n => (t:V)) hw
    change (space D n).starProjection ((c:V)+A f+z) = 0 at x₀
    have sum : (c:V)+z+A f = c+A f+z := by abel
    have h := chart c f z
    dsimp only at h
    rw [sum,x₀,norm_zero,mul_zero,add_zero] at h
    have f₀ : (f:V) = 0 := norm_eq_zero.mp (by
      linarith only [h,norm_nonneg ((c:V)+z),norm_nonneg (D.op f),norm_nonneg (f:V)])
    have cz : (c:V)+z = 0 := norm_eq_zero.mp (by
      linarith only [h,norm_nonneg ((c:V)+z),norm_nonneg (D.op f),norm_nonneg (f:V)])
    have hs := ((mem_spatialSpace D S n _).mp ((mem_transverseSpace D S ψ n _).mp c.property).1).2.1
    have sz := ((mem_scalarSpace D S n _).mp z.property).2
    have z₀ := congrArg S cz
    rw [map_add,hs,sz,zero_add,map_zero] at z₀
    rw [z₀,add_zero] at cz
    exact Prod.ext (Subtype.ext cz) (Prod.ext (Subtype.ext f₀) (Subtype.ext z₀))
  exact fun x y eqn => sub_eq_zero.mp (kernel (x-y) ((F.map_sub x y).trans (sub_eq_zero.mpr eqn)))

/-- Explicit phase-slice tolerance when the scalar coordinate bound and the
full Galerkin gap are given. The raw perturbation bound only enters the cutoff. -/
theorem cofinal_signature_at (A S : End ℝ V) (hA : A.IsSymmetric) (hS : S.IsSymmetric)
    (idS : ∀ v, S (S v) = S v) (refGauge : ∀ v, S (D.op (S v)) = 0)
    (invWin : ∀ n v, v ∈ space D n → S v ∈ space D n)
    (p : V) (sp : S p = p) (dp : D.op p = 0) (phase : A p ≠ 0)
    (mixed : ∀ f, S f = f → S (A f-D.op f) = 0 ∧ S (D.op (A f-D.op f)) = 0)
    (square : ∀ f, A (A (S f)) = S (A (A (S f))))
    {M : ℝ} (hM : 0 ≤ M) (bounded : ∀ v, ‖A v-D.op v‖ ≤ M*‖v‖)
    (reg : Gap A 0) {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ)
    (charts : ∀ᶠ n : ℕ in atTop, ∀ c ∈ space D n, ∀ z ∈ space D n,
      ∀ f : V, S f = f → ⟪c,A p⟫ = 0 →
      let x := (space D n).starProjection (c+z+A f)
      ‖z‖ ≤ ‖x‖ → ‖D.op f‖ ≤ ‖x‖ →
      ‖c+z‖ + ‖x‖ + ‖f‖ + ‖D.op f‖ ≤ L*‖x‖)
    (low : ∀ᶠ n : ℕ in atTop, ∀ x : space D n, δ*‖x‖ ≤ ‖compress D n A x‖) :
    ∀ᶠ n : ℕ in atTop, ∀ J : QuadraticForm ℝ (transverseSpace D S (A p) n),
      (∀ c, |J c| ≤ (δ/(4*L^2))*‖c‖^2) →
      below (compress D n A) 0 =
        (sigNeg (((energy A).restrict (transverseSpace D S (A p) n)) + J) : ℤ) +
          (finrank ℝ (scalarSpace D S n) : ℤ) := by
  have hL₀ := zero_lt_one.trans_le hL
  let ε := δ / (4*(M+1)*L^2)
  have he : 0 < ε := by dsimp only [ε]; positivity
  have coeff : M*ε*L^2 ≤ δ/4 := by
    calc
      _ ≤ (M+1)*ε*L^2 := by gcongr; linarith
      _ = _ := by dsimp [ε]; field_simp
  have orth (v : V) : S (A (S v)) = 0 := by
    have o := (mixed (S v) (idS v)).1
    rwa [map_sub,refGauge,sub_zero] at o
  let η := δ/(4*L^2)
  have hη : 0 < η := by dsimp [η]; positivity
  have ηL : η*L^2 = δ/4 := by dsimp [η]; field_simp
  filter_upwards [charts,phase_lower D (A p) phase,low,
    eventual_quadratic_error D A S hA hS invWin hM he bounded] with n ch ph gap near
  let W := space D n
  let T := transverseSpace D S (A p) n
  let Z := scalarSpace D S n
  let Y := adaptedLift A T Z
  let F := W.orthogonalProjectionOnto.toLinearMap.comp Y
  have scalar (f : Z) := ((mem_scalarSpace D S n _).mp f.property).2
  have spatial (c : T) := (mem_transverseSpace D S (A p) n _).mp c.property
  have chart (c : T) (f z : Z) :
      let x := W.starProjection ((c:V)+z+A f)
      ‖(c:V)+z‖ + ‖x‖ + ‖(f:V)‖ + ‖D.op f‖ ≤ L*‖x‖ := by
    have comp := components D A S hS refGauge n (spatial c).1 z.property f.property (mixed _ (scalar f))
    exact ch _ (((mem_spatialSpace D S n _).mp (spatial c).1).1) _ (((mem_scalarSpace D S n _).mp z.property).1)
      _ (scalar f) (spatial c).2 comp.1 comp.2
  have pw : p ∈ Z := (mem_scalarSpace D S n p).mpr ⟨Submodule.subset_span
    ⟨0,by simp,by simpa only [zero_smul] using dp⟩,sp⟩
  have detected : W.starProjection (A p) ≠ 0 := norm_ne_zero_iff.mp
    (lt_of_lt_of_le (half_pos (norm_pos_iff.mpr phase)) ph).ne'
  have onto : Function.Surjective F := by
    intro x
    obtain ⟨c,hc,f,hf,z,hz,eqn⟩ := projected_decompose D S hS idS refGauge n A (invWin n)
      (fun f hf => mixed f (((mem_scalarSpace D S n _).mp hf).2)) p pw dp detected x
    refine ⟨(⟨c,hc⟩,⟨f,hf⟩,⟨z,hz⟩),Subtype.ext ?_⟩
    change W.starProjection (c + A f + z) = _
    rw [show c + A f + z = c+z+A f by abel]
    exact eqn
  have small (w : T × Z × Z) :
      let y := Y w; let x := W.starProjection y
      |⟪A y,y⟫-⟪A x,x⟫| ≤ (δ/4)*‖x‖^2 := by
    obtain ⟨c,f,z⟩ := w
    let y := (c:V)+z+A f
    let x := W.starProjection y
    have eqn : (c:V)+A f+z = y := by dsimp only [y]; abel
    have value : Y (c,f,z) = y := eqn
    change |⟪A (Y (c,f,z)), Y (c,f,z)⟫-⟪A (W.starProjection (Y (c,f,z))),W.starProjection (Y (c,f,z))⟫| ≤
      (δ/4)*‖W.starProjection (Y (c,f,z))‖^2
    rw [value]
    have bw := W.add_mem (((mem_spatialSpace D S n _).mp (spatial c).1).1)
      (((mem_scalarSpace D S n _).mp z.property).1)
    have er := near ((c:V)+z) bw _ (((mem_scalarSpace D S n _).mp f.property).1)
      (by simpa only [scalar f] using orth f) (by simpa only [scalar f] using square f)
    have budget := chart c f z
    change ‖(c:V)+z‖+‖x‖+‖(f:V)‖+‖D.op f‖ ≤ L*‖x‖ at budget
    have h₁ : ‖(c:V)+z‖ + ‖x‖ ≤ L*‖x‖ := by linarith only [budget,norm_nonneg (f:V),norm_nonneg (D.op f)]
    have h₂ : ‖(f:V)‖ + ‖D.op f‖ ≤ L*‖x‖ := by linarith only [budget,norm_nonneg ((c:V)+z),norm_nonneg x]
    apply er.trans
    calc
      M*(‖(c:V)+z‖+‖x‖)*(ε*(‖(f:V)‖+‖D.op f‖)) ≤ M*(L*‖x‖)*(ε*(L*‖x‖)) := by gcongr
      _ = (M*ε*L^2)*‖x‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right coeff (sq_nonneg _)
  intro J boundJ
  let R := (energy A).comp Y + J.comp (LinearMap.fst ℝ T (Z × Z))
  have total (w : T × Z × Z) : |R w - ⟪compress D n A (F w),F w⟫| ≤ (δ/2)*‖F w‖^2 := by
    obtain ⟨c,f,z⟩ := w
    let y := Y (c,f,z)
    let x := W.starProjection y
    have eqn : (c:V)+z+A f = y := by change _ = (c:V)+A f+z; abel
    have budget := chart c f z
    dsimp only at budget
    rw [eqn] at budget
    change ‖(c:V)+z‖+‖x‖+‖(f:V)‖+‖D.op f‖ ≤ L*‖x‖ at budget
    have cperp := scalar_perp hS ((mem_spatialSpace D S n _).mp (spatial c).1).2.1 (scalar z)
    have cpart : ‖(c:V)‖ ≤ ‖(c:V)+z‖ := component_le (by
      rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (c:V) (z:V),cperp,add_zero])
    have cb : ‖c‖ ≤ L*‖x‖ := cpart.trans (by
      linarith only [budget,norm_nonneg x,norm_nonneg (f:V),norm_nonneg (D.op f)])
    have jb : |J c| ≤ (δ/4)*‖x‖^2 := calc
      _ ≤ η*‖c‖^2 := boundJ c
      _ ≤ η*(L*‖x‖)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) cb _) hη.le
      _ = _ := by rw [mul_pow,← mul_assoc,ηL]
    have err := small (c,f,z)
    change |⟪A y,y⟫-⟪A x,x⟫| ≤ (δ/4)*‖x‖^2 at err
    have ip : ⟪compress D n A (F (c,f,z)),F (c,f,z)⟫ = ⟪A x,x⟫ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (F (c,f,z)) (A x)
    rw [ip]
    change |(⟪A y,y⟫+J c) - ⟪A x,x⟫| ≤ (δ/2)*‖x‖^2
    rw [show (⟪A y,y⟫+J c) - ⟪A x,x⟫ = (⟪A y,y⟫-⟪A x,x⟫) + J c by ring]
    exact (abs_add_le ..).trans (by linarith only [err,jb])
  have app := signature_of_close_form (compress D n A) (symmetric_compress D n hA) R F
    ⟨coordinate_injective D A S (A p) n L chart,onto⟩ hδ
    (fun x => by simpa only [zero_smul,sub_zero] using gap x) total
  have inj : Function.Injective (A.comp Z.subtype) := by
    intro f z eqn
    have d : A ((f:V)-z) = 0 := (A.map_sub ..).trans (sub_eq_zero.mpr eqn)
    exact Subtype.ext (sub_eq_zero.mp (reg _ (by simpa only [zero_smul] using d)))
  have rank := adapted_index_with_form A S hA hS orth square T Z
    (fun c => ((mem_spatialSpace D S n _).mp (spatial c).1).2.1) scalar inj J
  rw [← signature_eq_below (symmetric_compress D n hA)]
  exact_mod_cast app.symm.trans rank

/-- The constrained stationary index is stable under an entire fixed ball of
quadratic perturbations, uniformly over the large reference windows. -/
theorem cofinal_stable_signature (A S : End ℝ V) (hA : A.IsSymmetric) (hS : S.IsSymmetric)
    (idS : ∀ v, S (S v) = S v) (refGauge : ∀ v, S (D.op (S v)) = 0)
    (invWin : ∀ n v, v ∈ space D n → S v ∈ space D n)
    (invKer : ∀ v, D.op v = 0 → D.op (S v) = 0)
    (p : V) (sp : S p = p) (dp : D.op p = 0) (phase : A p ≠ 0)
    (constants : ∀ v, S v = v → D.op v = 0 → ∃ t : ℝ, v = t • p)
    (mixed : ∀ f, S f = f → S (A f-D.op f) = 0 ∧ S (D.op (A f-D.op f)) = 0)
    (square : ∀ f, A (A (S f)) = S (A (A (S f))))
    {M : ℝ} (hM : 0 ≤ M) (bounded : ∀ v, ‖A v-D.op v‖ ≤ M*‖v‖)
    (b : Resolution A) (reg : Gap A 0) :
    ∃ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ J : QuadraticForm ℝ (transverseSpace D S (A p) n),
      (∀ c, |J c| ≤ η*‖c‖^2) →
      below (compress D n A) 0 =
        (sigNeg (((energy A).restrict (transverseSpace D S (A p) n)) + J) : ℤ) +
          (finrank ℝ (scalarSpace D S n) : ℤ) := by
  obtain ⟨C,hC,split⟩ := scalar_gap_split D S hS invKer p constants
  obtain ⟨L,hL,charts⟩ := coordinate_bounds D A S p phase hC hM bounded split
  obtain ⟨δ,hδ,low⟩ := eventually_gap_lower D hM bounded hA b reg
  refine ⟨δ/(4*L^2),by have := zero_lt_one.trans_le hL; positivity,?_⟩
  apply cofinal_signature_at D A S hA hS idS refGauge invWin p sp dp phase mixed square hM
    bounded reg hL hδ charts
  filter_upwards [low] with n hn x
  simpa only [zero_smul,sub_zero] using hn x

/-- At a regular endpoint the strict negative count of the full, unmodified
reference compression equals the count on ordinary phase-reduced Coulomb
tests plus the number of scalar tests, at every sufficiently large cutoff. -/
theorem cofinal_gauge_index (A S : End ℝ V) (hA : A.IsSymmetric) (hS : S.IsSymmetric)
    (idS : ∀ v, S (S v) = S v) (refGauge : ∀ v, S (D.op (S v)) = 0)
    (invWin : ∀ n v, v ∈ space D n → S v ∈ space D n)
    (invKer : ∀ v, D.op v = 0 → D.op (S v) = 0)
    (p : V) (sp : S p = p) (dp : D.op p = 0) (phase : A p ≠ 0)
    (constants : ∀ v, S v = v → D.op v = 0 → ∃ t : ℝ, v = t • p)
    (mixed : ∀ f, S f = f → S (A f-D.op f) = 0 ∧ S (D.op (A f-D.op f)) = 0)
    (square : ∀ f, A (A (S f)) = S (A (A (S f))))
    {M : ℝ} (hM : 0 ≤ M) (bounded : ∀ v, ‖A v-D.op v‖ ≤ M*‖v‖)
    (b : Resolution A) (reg : Gap A 0) :
    ∀ᶠ n : ℕ in atTop, below (compress D n A) 0 =
      below (compression A (transverseSpace D S (A p) n)) 0 + (finrank ℝ (scalarSpace D S n) : ℤ) := by
  obtain ⟨η,hη,near⟩ := cofinal_stable_signature D A S hA hS idS refGauge invWin invKer p sp dp
    phase constants mixed square hM bounded b reg
  filter_upwards [near] with n hn
  have h := hn 0 (fun c => by change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity)
  rw [compression_count A _ hA,add_zero] at *
  exact h

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex
