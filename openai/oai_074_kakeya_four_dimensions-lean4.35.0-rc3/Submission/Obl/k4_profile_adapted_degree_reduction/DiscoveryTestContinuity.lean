import Submission.Obl.k4_profile_adapted_degree_reduction.ParametricBaseOscillation
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeBox
import Submission.Obl.k4_profile_adapted_degree_reduction.ClearedIntercept

namespace Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine

open Set MvPolynomial
open Submission.Lib.K4CubicTests

noncomputable section

/-- Direction, chosen hidden coordinate, and potential-window center.
All may be selected after the continuity mesh. -/
abbrev DiscoveryParams := (Fin 3 → ℝ) × (ℝ × ℝ)

def discoveryTests (a : ℝ) (b g P : MvPolynomial (Fin 3) ℝ)
    (zp : (Fin 3 → ℝ) × DiscoveryParams) : Fin 5 → ℝ :=
  ![eval zp.1 (clearedRow a b (g-C zp.2.2.2) zp.2.1),
    eval zp.1 (cubicJet zp.2.1 P),
    a*zp.2.2.1^2+eval zp.1 b*zp.2.2.1+eval zp.1 g-zp.2.2.2,
    2*a*zp.2.2.1+eval zp.1 b,
    eval zp.1 P+zp.2.2.2]

/-- All discovery tests are jointly continuous in the base, direction,
hidden coordinate and center; the center is not frozen after sampling. -/
theorem continuous_discoveryTests (a : ℝ) (b g P : MvPolynomial (Fin 3) ℝ) :
    Continuous (discoveryTests a b g P) := by
  have hc (Q : MvPolynomial (Fin 3) ℝ) :
      Continuous (fun zp : (Fin 3 → ℝ) × DiscoveryParams => eval zp.1 Q) :=
    Q.continuous_eval.comp continuous_fst
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun zp : (Fin 3 → ℝ) × DiscoveryParams =>
      eval zp.1 (clearedRow a b (g-C zp.2.2.2) zp.2.1))
    simp_rw [clearedRow_sub_const]
    simp only [clearedRow,interceptRow,polynomialDirectionalDerivative,map_add,map_sub,map_neg,map_mul,map_pow,
      map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add,eval_C,map_ofNat]
    fun_prop
  · change Continuous (fun zp : (Fin 3 → ℝ) × DiscoveryParams => eval zp.1 (cubicJet zp.2.1 P))
    simp only [cubicJet,eval_polynomialDirectionalDerivative_cube]
    fun_prop
  · change Continuous (fun zp : (Fin 3 → ℝ) × DiscoveryParams =>
      a*zp.2.2.1^2+eval zp.1 b*zp.2.2.1+eval zp.1 g-zp.2.2.2)
    fun_prop
  · change Continuous (fun zp : (Fin 3 → ℝ) × DiscoveryParams => 2*a*zp.2.2.1+eval zp.1 b)
    fun_prop
  · change Continuous (fun zp : (Fin 3 → ℝ) × DiscoveryParams => eval zp.1 P+zp.2.2.2)
    fun_prop

/-- One sufficiently fine ORIGINAL base mesh transfers every discovery
test uniformly over all later bounded centers, hidden values and witness
directions, including tuples chosen with an actual fine component. -/
theorem exists_discovery_test_mesh (a : ℝ) (b g P : MvPolynomial (Fin 3) ℝ)
    (baseBound directionBound hiddenBound centerBound : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ (z z' dir : Fin 3 → ℝ) (hidden center : ℝ),
        (∀ i, |z i| ≤ baseBound) → (∀ i, |z' i| ≤ baseBound) →
        (∀ i, |dir i| ≤ directionBound) → |hidden| ≤ hiddenBound → |center| ≤ centerBound →
        (fun i => ⌊z i/mesh⌋) = (fun i => ⌊z' i/mesh⌋) →
        ∀ i : Fin 5, |discoveryTests a b g P (z,(dir,hidden,center)) i-
          discoveryTests a b g P (z',(dir,hidden,center)) i| ≤ ε := by
  let Params : Set DiscoveryParams :=
    Icc (fun _ => -directionBound) (fun _ => directionBound) ×ˢ
      (Icc (-hiddenBound) hiddenBound ×ˢ Icc (-centerBound) centerBound)
  have hParams : IsCompact Params := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨meshMax,hmMax,hgrid⟩ := exists_mesh_for_parametric_base_oscillation
    (discoveryTests a b g P) (continuous_discoveryTests a b g P) baseBound Params hParams hε
  refine ⟨meshMax,hmMax,?_⟩
  intro mesh hm hsmall z z' dir hidden center hz hz' hd hh hc hcode i
  have hp : (dir,hidden,center) ∈ Params :=
    ⟨⟨fun i => (abs_le.mp (hd i)).1,fun i => (abs_le.mp (hd i)).2⟩,abs_le.mp hh,abs_le.mp hc⟩
  have hh := (dist_pi_le_iff hε.le).mp (hgrid mesh hm hsmall z z' (dir,hidden,center) hz hz' hp hcode) i
  simpa only [Real.dist_eq] using hh

/-- Numerical transfer of a small test and of a genuine hidden-derivative
floor. This applies to the real event representatives of the box carrier. -/
theorem discovery_test_transfer {u v ε η : ℝ}
    (hclose : |u-v| ≤ ε) (hsmall : |v| ≤ η) : |u| ≤ η+ε := by
  have hh := abs_add_le (u-v) v
  rw [sub_add_cancel] at hh
  linarith

theorem discovery_floor_transfer {u v ε floor : ℝ}
    (hclose : |u-v| ≤ ε) (hfloor : floor ≤ |v|) (hε : ε ≤ floor/2) :
    floor/2 ≤ |u| := by
  have hh := abs_add_le (v-u) u
  rw [sub_add_cancel,abs_sub_comm] at hh
  linarith

end
end Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine
