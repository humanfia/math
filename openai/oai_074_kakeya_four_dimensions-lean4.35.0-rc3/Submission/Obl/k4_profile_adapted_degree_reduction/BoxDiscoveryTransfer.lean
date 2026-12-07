import Submission.Obl.k4_profile_adapted_degree_reduction.BoxVelocityPolynomial
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeDiscoveryTransfer
import Submission.Lib.K4PolynomialRemezThree.Comparison

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4CubicTests Submission.Lib.K4PotentialPlaneMenus

noncomputable section

theorem cubicJet_add_C (dir : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) (c : ℝ) :
    cubicJet dir (P+C c) = cubicJet dir P := by
  simp [cubicJet,polynomialDirectionalDerivative]

theorem eval_toBox_unbox (K : ℝ) (hK : 0 < K) (z : Fin 3 → ℝ)
    (P : MvPolynomial (Fin 3) ℝ) :
    eval z (toBox K P) = eval (DiscoveryCells.unbox K z) P := by
  have hh := eval_toBox K hK.ne' (DiscoveryCells.unbox K z) P
  rwa [DiscoveryCells.boxMap_unbox hK] at hh

set_option maxHeartbeats 1200000 in
/-- Rescaling the actual many-direction tuple preserves all its tests,
with only the explicit diagonal determinant and homogeneous jet factors. -/
theorem native_discovery_to_box (n : ℕ) (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ)
    (center κ stripWidth rowError cubicError fitError velError slopeCap K : ℝ)
    (hK : 1 ≤ K) (z : Fin 3 → ℝ) (StateGood : ℝ → Prop)
    (hpoint : NativeDiscoveryPointWith n a b (Q₀-P) P center κ stripWidth
      rowError cubicError fitError slopeCap (DiscoveryCells.unbox K z)
      (fun dir => |eval (fun i => dir i) Pk| ≤ velError) StateGood) :
    let Pb := toBox K P+C center
    let gb := toBox K Q₀-Pb
    ∃ xi : ℝ, StateGood xi ∧ ∃ wit : Fin (n+1) → EuclideanSpace ℝ (Fin 3),
      (∀ i, wit i 0 = 1 ∧ ‖wit i‖ ≤ 2*(1+4*κ)) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → stripWidth^2/(4*K^2) ≤
        |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit i,wit j,wit k] r) t)|) ∧
      (∀ i, |eval z (clearedRow a (toBox K b) gb (fun k => wit i k))| ≤ 9*rowError) ∧
      (∀ i, |eval z (cubicJet (fun k => wit i k) Pb)| ≤ 27*cubicError) ∧
      (∀ i, |eval (fun k => wit i k) (velocityToBox K Pk)| ≤ velError) ∧
      |a*xi^2+eval z (toBox K b)*xi+eval z gb| ≤ fitError ∧
      κ⁻¹/2 ≤ |2*a*xi+eval z (toBox K b)| := by
  intro Pb gb
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let x := DiscoveryCells.unbox K z
  have hx : boxMap K x = z := DiscoveryCells.boxMap_unbox hK0 z
  have hg : gb = toBox K ((Q₀-P)-C center) := by
    simp only [gb,Pb,map_sub,toBox_C]
    ring
  obtain ⟨xi,hState,witness,hGood,hDir,hDet,hRow,hCubic,hFit,hFloor,hSlope,hPotential⟩ := hpoint
  let wit i : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (boxDirection K (fun k => witness i k))
  refine ⟨xi,hState,wit,fun i => ⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · exact (boxDirection_zero K _).trans (hDir i).1
  · exact (norm_boxDirection_le K hK (witness i)).trans
      (mul_le_mul_of_nonneg_left (hDir i).2 (by norm_num))
  · intro i j k hij hik hjk
    change stripWidth^2/(4*K^2) ≤ |Matrix.det (Matrix.of fun r t : Fin 3 =>
      (![boxDirection K (fun t => witness i t),boxDirection K (fun t => witness j t),
        boxDirection K (fun t => witness k t)] r) t)|
    rw [boxDirection_determinant K hK0.ne',abs_div,abs_of_pos (by positivity : 0 < 4*K^2)]
    exact div_le_div_of_nonneg_right (hDet i j k hij hik hjk) (by positivity)
  · intro i
    change |eval z (clearedRow a (toBox K b) gb (boxDirection K (fun k => witness i k)))| ≤ _
    have heq := eval_clearedRow_box K hK0.ne' a b ((Q₀-P)-C center)
      (fun k => witness i k) x
    rw [hx] at heq
    change eval z (clearedRow a (toBox K b) (toBox K ((Q₀-P)-C center))
      (boxDirection K (fun k => witness i k))) =
        9*eval x (clearedRow a b ((Q₀-P)-C center) (fun k => witness i k)) at heq
    rw [hg,heq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 9)]
    exact mul_le_mul_of_nonneg_left (hRow i) (by norm_num)
  · intro i
    change |eval z (cubicJet (boxDirection K (fun k => witness i k)) (toBox K P+C center))| ≤ _
    have heq := eval_cubicJet_box K hK0.ne' P (fun k => witness i k) x
    rw [hx] at heq
    change eval z (cubicJet (boxDirection K (fun k => witness i k)) (toBox K P)) =
      27*eval x (cubicJet (fun k => witness i k) P) at heq
    rw [cubicJet_add_C,heq,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 27)]
    exact mul_le_mul_of_nonneg_left (hCubic i) (by norm_num)
  · intro i
    change |eval (boxDirection K (fun k => witness i k)) (velocityToBox K Pk)| ≤ _
    rw [eval_velocityToBox K hK0.ne']
    exact hGood i
  · have heq : a*xi^2+eval z (toBox K b)*xi+eval z gb =
        a*xi^2+eval x b*xi+eval x (Q₀-P)-center := by
      rw [hg,eval_toBox_unbox K hK0,eval_toBox_unbox K hK0,eval_sub,eval_C]
      ring
    rw [heq]
    exact hFit
  · rw [eval_toBox_unbox K hK0]
    exact hFloor

/-- The discriminant is controlled by the actual residual and slope;
large absolute hidden heights do not enter its bound. -/
theorem abs_disc_of_residual (a xi S E : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
    (z : Fin 3 → ℝ) (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hslope : |2*a*xi+eval z b| ≤ S)
    (hfit : |a*xi^2+eval z b*xi+eval z g| ≤ E) :
    |eval z (disc a b g)| ≤ S^2+4*|a| *E := by
  have heq : eval z (disc a b g) =
      (2*a*xi+eval z b)^2-4*a*(a*xi^2+eval z b*xi+eval z g) := by
    rw [eval_disc]
    ring
  rw [heq]
  apply (abs_sub _ _).trans
  rw [abs_pow,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hslope 2)
    (mul_le_mul_of_nonneg_left hfit (by positivity))

/-- The artificial source supplies global engine conditioning by an
IMPORTED degree-only Remez bound, independently of atlas coefficient size. -/
theorem discovery_box_global_bounds (q : ℕ) (hq : 2 ≤ q)
    (a : ℝ) (b Q₀ P : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) (hQ : Q₀.totalDegree ≤ 2) (hP : P.totalDegree ≤ q)
    (center κ fitError slopeCap K v : ℝ) (hK : 1 ≤ K)
    (hκ : 0 ≤ κ) (hfit : 0 ≤ fitError) (hslope : 0 ≤ slopeCap)
    (hv : 0 < v) (hv1 : v ≤ 1) (Carrier : Set (Fin 3 → ℝ))
    (hCarrier : Carrier ⊆ Icc (0 : Fin 3 → ℝ) 1)
    (hvolume : ENNReal.ofReal v ≤ volume Carrier)
    (hpoint : ∀ z ∈ Carrier, ∃ xi : ℝ,
      |a*xi^2+eval (DiscoveryCells.unbox K z) b*xi+
        eval (DiscoveryCells.unbox K z) (Q₀-P)-center| ≤ fitError ∧
      |2*a*xi+eval (DiscoveryCells.unbox K z) b| ≤ slopeCap ∧
      |eval (DiscoveryCells.unbox K z) P+center| ≤ κ+fitError) :
    let Pb := toBox K P+C center
    let gb := toBox K Q₀-Pb
    ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
      |eval z Pb| ≤ (32*((q : ℝ)+1)/v)^(3*q)*(κ+fitError) ∧
      |eval z (disc a (toBox K b) gb)| ≤
        (32*((q : ℝ)+1)/v)^(3*q)*(slopeCap^2+4*|a| *fitError) := by
  intro Pb gb
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hPb : Pb.totalDegree ≤ q := (totalDegree_add _ _).trans
    (max_le ((totalDegree_toBox K P).trans hP) (by simp))
  have hgb : gb.totalDegree ≤ q := (totalDegree_sub _ _).trans
    (max_le ((totalDegree_toBox K Q₀).trans (hQ.trans hq)) hPb)
  have hbb : (toBox K b).totalDegree ≤ 1 := (totalDegree_toBox K b).trans hb
  have hDisc : (disc a (toBox K b) gb).totalDegree ≤ q := by
    unfold disc
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_pow _ _).trans (by nlinarith)
    · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using hgb)
  have hPointP z (hz : z ∈ Carrier) : |eval z Pb| ≤ κ+fitError := by
    obtain ⟨xi,hres,hs,hp⟩ := hpoint z hz
    have hx := DiscoveryCells.boxMap_unbox hK0 z
    change |eval z (toBox K P+C center)| ≤ _
    rw [eval_add,eval_C,eval_toBox_unbox K hK0]
    exact hp
  have hPointD z (hz : z ∈ Carrier) : |eval z (disc a (toBox K b) gb)| ≤
      slopeCap^2+4*|a| *fitError := by
    obtain ⟨xi,hres,hs,hp⟩ := hpoint z hz
    have hx := DiscoveryCells.boxMap_unbox hK0 z
    have heq : eval z gb = eval (DiscoveryCells.unbox K z) (Q₀-P)-center := by
      change eval z (toBox K Q₀-(toBox K P+C center)) = _
      rw [eval_sub,eval_add,eval_C,eval_toBox_unbox K hK0,eval_toBox_unbox K hK0,eval_sub]
      ring
    apply abs_disc_of_residual a xi slopeCap fitError _ gb z hslope hfit
    · rw [eval_toBox_unbox K hK0]
      exact hs
    · rw [heq,eval_toBox_unbox K hK0]
      convert hres using 2 <;> ring
  have hGlobalP := Submission.Lib.K4PolynomialRemezThree.polynomial_remez_fin3 q Pb hPb Carrier
    hv hv1 (by positivity) hCarrier hvolume hPointP
  have hGlobalD := Submission.Lib.K4PolynomialRemezThree.polynomial_remez_fin3 q _ hDisc Carrier
    hv hv1 (by positivity) hCarrier hvolume hPointD
  exact fun z hz => ⟨hGlobalP z hz,hGlobalD z hz⟩

end
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
