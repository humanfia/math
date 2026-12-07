import Submission.Lib.FramedHeatTrace
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Geometry
import Submission.Obl.Weinstein__boundedCurvatureGaussianCount.CurvatureBand
import Submission.Obl.Weinstein__boundedCurvatureGaussianCount.GaussianCount

namespace Submission.Obl.Weinstein__boundedCurvatureGaussianCount.PhysicalBandTrace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open Submission.Lib.FramedHeatTrace Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
open SpectralBands Real MeasureTheory Set
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} {g : Background a c} {r t : ℝ} {u : Configuration I M}

/-- Realization of the algebraic band as continuous Euclidean sections. -/
private def bandContinuous (g : Background a c) (r : ℝ) (u : Configuration I M) (t : ℝ) (J : Set ℝ) :
    band g r u t J →ₗ[ℝ] C(M,Fiber) where
  toFun v := ⟨fun x => fiberEquiv (v.val x),fiberEquiv.continuous.comp (band_continuous g v.property)⟩
  map_add' v w := ContinuousMap.ext fun x => map_add fiberEquiv (v.val x) (w.val x)
  map_smul' b v := ContinuousMap.ext fun x => map_smul fiberEquiv b (v.val x)

/-- Every finite-dimensional band contains finitely many basis vectors, bounded
in number by the real algebraic rank of the band. -/
theorem count_modes [IsFiniteMeasure g.vol] (m : Modes g r u t) (J : Set ℝ)
    [FiniteDimensional ℝ (band g r u t J)] :
    ∃ s : Finset m.carrier, (∀ i, i ∈ s ↔ m.ev i ∈ J) ∧ s.card ≤ Module.finrank ℝ (band g r u t J) := by
  classical
  let I₀ := {i : m.carrier // m.ev i ∈ J}
  let v (i : I₀) : band g r u t J := ⟨i.val.val,Submodule.subset_span ⟨m.ev i.val,i.property,m.eigen i.val⟩⟩
  let L := (ContinuousMap.toLp (E := Fiber) 2 g.vol ℝ).toLinearMap.comp (bandContinuous g r u t J)
  have hl (i : I₀) : L (v i) = m.basis i.val := Lp.ext
    ((ContinuousMap.coeFn_toLp g.vol (𝕜 := ℝ) (bandContinuous g r u t J (v i))).trans (m.represents i.val).symm)
  have hi : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp L
    convert m.basis.orthonormal.linearIndependent.comp (fun i : I₀ => i.val) Subtype.val_injective using 1
    exact funext hl
  let _ := hi.finite
  let _ : Fintype I₀ := Fintype.ofFinite _
  let ι : I₀ ↪ m.carrier := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨Finset.univ.map ι,fun i => ?_,?_⟩
  · constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      exact j.property
    · intro hj
      exact Finset.mem_map.mpr ⟨⟨i,hj⟩,Finset.mem_univ _,rfl⟩
  · rw [Finset.card_map,Finset.card_univ]
    exact hi.fintype_card_le_finrank

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]

/-- The absolute Gaussian sum has the three-dimensional band scale in the
actual physical Hilbert basis, for every spectral width and every curvature pair. -/
theorem gaussian (g : Background a c) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ (1:ℝ), ∀ (r : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M)),
      1 ≤ r → IsExteriorDerivative I P F → (∀ x j, |g.frame.magnetic F x j| ≤ B*r) →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ (m : Modes g r ⟨P,F,0⟩ t) (W : ℝ), 0 < W →
      Summable (fun i => exp (-((m.ev i/W)^2))) ∧
      (∑' i, exp (-((m.ev i/W)^2))) ≤ C*(r+W^2)*sqrt (r+W^2) := by
  let _ := Submission.Obl.Weinstein__spinorCouplingGradingDifference.background_data g
  let _ := BackgroundData.finite (g := g)
  obtain ⟨K,hK,hcount⟩ := CurvatureBand.band_bound g B hB
  refine ⟨max 1 (GaussianTrace.constant*K),le_max_left ..,?_⟩
  intro r P F hr hF hm t ht m W hW
  have hc (Λ : ℝ) (_ : 0 ≤ Λ) : ∃ s : Finset m.carrier, (∀ i, i ∈ s ↔ |m.ev i| ≤ Λ) ∧
      (s.card:ℝ) ≤ K*(r+Λ^2)*sqrt (r+Λ^2) := by
    let J := {e : ℝ | |e| ≤ Λ}
    obtain ⟨hfin,hcnt⟩ := hcount r P F hr hF hm t ht Λ J (fun e he => he)
    let _ := hfin
    obtain ⟨s,hs,hcard⟩ := count_modes m J
    exact ⟨s,hs,(Nat.cast_le.mpr hcard).trans hcnt⟩
  obtain ⟨hs,hv⟩ := GaussianTrace.gaussian_of_count m.ev (zero_le_one.trans hK) (zero_le_one.trans hr) hc hW
  refine ⟨hs,hv.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (sqrt_nonneg _)

/-- The unsigned trace at heat time 1/(4r⁶ᐟ⁵) is uniformly O(r⁹ᐟ⁵). -/
theorem unsigned (g : Background a c) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ (1:ℝ), ∀ (r : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M)),
      1 ≤ r → IsExteriorDerivative I P F → (∀ x j, |g.frame.magnetic F x j| ≤ B*r) →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ m : Modes g r ⟨P,F,0⟩ t,
      Summable (fun i => exp (-(m.ev i)^2/(4*r^(6/5:ℝ)))) ∧
      (∑' i, exp (-(m.ev i)^2/(4*r^(6/5:ℝ)))) ≤ C*r^(9/5:ℝ) := by
  obtain ⟨K,hK,hG⟩ := gaussian g B hB
  refine ⟨max 1 (K*5*sqrt 5),le_max_left ..,?_⟩
  intro r P F hr hF hm t ht m
  have hrp := zero_lt_one.trans_le hr
  let W := 2*r^(3/5:ℝ)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hw₂ : W^2 = 4*r^(6/5:ℝ) := by
    dsimp only [W]; rw [mul_pow,← rpow_natCast (r^(_ : ℝ)),← rpow_mul hrp.le]; norm_num
  have he (x : ℝ) : -((x/W)^2) = -x^2/(4*r^(6/5:ℝ)) := by rw [div_pow,hw₂,neg_div]
  obtain ⟨hs,hv⟩ := hG r P F hr hF hm t ht m W hW
  simp only [he,hw₂] at hs hv
  have hr' : r ≤ r^(6/5:ℝ) := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hr (by norm_num : (1:ℝ) ≤ 6/5)
  have hsum : r+4*r^(6/5:ℝ) ≤ 5*r^(6/5:ℝ) := by linarith only [hr']
  refine ⟨hs,hv.trans ?_⟩
  calc
    _ ≤ K*(5*r^(6/5:ℝ))*sqrt (5*r^(6/5:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hK)) (sqrt_le_sqrt hsum) (sqrt_nonneg _) (by positivity)
    _ = (K*5*sqrt 5)*r^(9/5:ℝ) := by
      rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 5),sqrt_eq_rpow (r^(6/5:ℝ)),← rpow_mul hrp.le]
      calc
        _ = (K*5*sqrt 5)*(r^(6/5:ℝ)*r^((6/5:ℝ)*(1/2:ℝ))) := by ring
        _ = _ := by rw [← rpow_add hrp]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (rpow_nonneg hrp.le _)

end
end Submission.Obl.Weinstein__boundedCurvatureGaussianCount.PhysicalBandTrace
