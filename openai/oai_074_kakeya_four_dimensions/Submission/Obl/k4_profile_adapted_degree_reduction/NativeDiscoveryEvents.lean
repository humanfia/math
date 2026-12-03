import Submission.Obl.k4_profile_adapted_degree_reduction.NativePolynomialEvents
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeClearedRows
import Submission.Obl.k4_profile_adapted_degree_reduction.DiscoveryTestContinuity

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open ConicEngine

noncomputable section

namespace ConicEngine.HiddenNative

/-- The discovery point uses the actual ORIGINAL event base and hidden
coordinate, with the hidden coordinate in old-thickness units. -/
theorem event_point_eq (Fr : Frame) (hq : Fr.q ≠ 0) (delta Bv : ℝ) (p : Ev) :
    Fin.snoc (fun i => NativeBaseLines.base Fr p i) ((Bv/delta)*graphPoint p.1 p.2 3) =
      point Fr delta Bv p.1 ((p.2-Fr.t₀)/Fr.q) := by
  rw [point_snoc]
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Fin.snoc_last]
    have hh := Fr.graphPoint_normTraj_three hq p.1 p.2
    exact congrArg (fun w => (Bv/delta)*w) hh.symm
  · simp only [Fin.snoc_castSucc,NativeBaseLines.base,WithLp.ofLp_toLp]
    exact (congrFun (PacketBaseDiameter.nativeBase_eq_baseAt Fr hq p.1 p.2) k).symm

/-- Values and both hidden derivatives of the discovery equation remain
in the exact original physical units. -/
theorem eval_event_test (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    {delta Bv : ℝ} (hdelta : delta ≠ 0) (hB : Bv ≠ 0) (R : Po) (p : Ev) :
    let z := Fin.snoc (fun i => NativeBaseLines.base Fr p i) ((Bv/delta)*graphPoint p.1 p.2 3)
    eval z (test Fr delta Bv R) = delta⁻¹*eval (graphPoint p.1 p.2) R ∧
    eval z (pderiv (3 : Fin 4) (test Fr delta Bv R)) =
      Bv⁻¹*eval (graphPoint p.1 p.2) (pderiv (3 : Fin 4) R) ∧
    eval z (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (test Fr delta Bv R))) =
      delta/Bv^2*eval (graphPoint p.1 p.2) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R)) := by
  dsimp only
  rw [event_point_eq Fr hq]
  have ht : Fr.t₀+Fr.q*((p.2-Fr.t₀)/Fr.q) = p.2 := by field_simp; ring
  rw [eval_test Fr hq hD hdelta hB,eval_test_hidden Fr hq hD hdelta hB,
    eval_test_hidden_twice Fr hq hD hdelta hB,ht]
  exact ⟨rfl,rfl,rfl⟩

end ConicEngine.HiddenNative

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Every genuine fine event supplies the residual, regular derivative,
curvature and centered-potential tests in the unchanged native hidden
normalization. The fine center may be chosen after the mesh. -/
theorem AtlasData.Valid.native_discovery_event_tests
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) (p : Ev) (hp : p ∈ d.F₂ a)
    (center error : ℝ)
    (hfit : |eval (graphPoint p.1 p.2) (R (d.Χ a))-
      eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-center| ≤ error) :
    let Fr := d.frameOf T j a
    let delta := δ Nk (r d.i)
    let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
    let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
    let gn := HiddenNative.quadC Qn-Pn
    let zn := fun i => NativeBaseLines.base Fr p i
    let xi := (B (γ (d.Χ a))/delta)*graphPoint p.1 p.2 3
    |HiddenNative.quadA Qn| ≤ Nk^α ∧
    (Nk^α)⁻¹ ≤ |2*HiddenNative.quadA Qn*xi+eval zn (HiddenNative.quadB Qn)| ∧
    |2*HiddenNative.quadA Qn*xi+eval zn (HiddenNative.quadB Qn)| ≤ Nk^α ∧
    |HiddenNative.quadA Qn*xi^2+eval zn (HiddenNative.quadB Qn)*xi+eval zn gn-center/delta| ≤ error/delta ∧
    |eval zn Pn+center/delta| ≤ Nk^α+error/delta := by
  intro Fr delta Qn Pn gn zn xi
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hK : 0 < Nk^α := Real.rpow_pos_of_pos hN0 _
  have hd0 : 0 < delta := by dsimp [delta,δ]; positivity
  have hBw : 0 < B (γ (d.Χ a)) := hB _
  have hq : Fr.q ≠ 0 := by dsimp [Fr,AtlasData.frameOf]; positivity
  have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
  have hD : IsUnit Fr.D.det := isUnit_iff_ne_zero.mpr hchart.1
  have hQ : Qn.totalDegree ≤ 2 := (HiddenNative.test_degree Fr delta _ _).trans hchart.2.2.2.2.1
  have hinc := hchart.2.2.2.2.2.2.2.2.2.2.1 p hp
  have hraw := (hchart.2.2.2.2.2.2.2.2.2.1 p.1 hinc.2.1).2.2 p.2 hinc.2.2.1
  have he := HiddenNative.eval_event_test Fr hq hD hd0.ne' hBw.ne' (R (d.Χ a)) p
  let point : Fin 4 → ℝ := Fin.snoc zn xi
  have hval : |eval point Qn| ≤ Nk^α := by
    rw [he.1,abs_mul,abs_of_pos (inv_pos.mpr hd0)]
    calc
      _ ≤ delta⁻¹*(Nk^α*delta) := mul_le_mul_of_nonneg_left hraw.2.1 (by positivity)
      _ = _ := by field_simp
  have hslopeEq : eval point (pderiv (3 : Fin 4) Qn) =
      2*HiddenNative.quadA Qn*xi+eval zn (HiddenNative.quadB Qn) := by
    rw [HiddenNative.eval_quad_hidden Qn hQ]
    ring
  have hslope : |eval point (pderiv (3 : Fin 4) Qn)| ≤ Nk^α := by
    rw [he.2.1,abs_mul,abs_of_pos (inv_pos.mpr hBw)]
    calc
      _ ≤ (B (γ (d.Χ a)))⁻¹*(Nk^α*B (γ (d.Χ a))) :=
        mul_le_mul_of_nonneg_left hraw.2.2.1 (by positivity)
      _ = _ := by field_simp
  have hfloor : (Nk^α)⁻¹ ≤ |eval point (pderiv (3 : Fin 4) Qn)| := by
    rw [he.2.1,abs_mul,abs_of_pos (inv_pos.mpr hBw)]
    calc
      _ = (B (γ (d.Χ a)))⁻¹*(B (γ (d.Χ a))/Nk^α) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hinc.2.2.2 (by positivity)
  have htwo : |2*HiddenNative.quadA Qn| ≤ Nk^α := by
    rw [← HiddenNative.eval_quad_hidden_twice Qn hQ point,he.2.2,
      abs_mul,abs_of_pos (div_pos hd0 (sq_pos_of_pos hBw))]
    calc
      _ ≤ delta/(B (γ (d.Χ a)))^2*(Nk^α*(B (γ (d.Χ a)))^2/delta) :=
        mul_le_mul_of_nonneg_left hraw.2.2.2 (by positivity)
      _ = _ := by field_simp
  have ha : |HiddenNative.quadA Qn| ≤ Nk^α := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at htwo
    linarith [abs_nonneg (HiddenNative.quadA Qn)]
  have hpEval : eval zn Pn = delta⁻¹*eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a) := by
    change eval zn (delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)) = _
    rw [MvPolynomial.smul_eval,NativeBaseLines.eval_native_potential Fr hq hD]
  have hresEq : HiddenNative.quadA Qn*xi^2+eval zn (HiddenNative.quadB Qn)*xi+eval zn gn-center/delta =
      delta⁻¹*(eval (graphPoint p.1 p.2) (R (d.Χ a))-
        eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-center) := by
    have hh := HiddenNative.eval_quad Qn hQ zn xi
    rw [he.1] at hh
    simp only [gn,map_sub,hpEval]
    linear_combination -hh
  have hres : |HiddenNative.quadA Qn*xi^2+eval zn (HiddenNative.quadB Qn)*xi+eval zn gn-center/delta| ≤ error/delta := by
    rw [hresEq,abs_mul,abs_of_pos (inv_pos.mpr hd0),div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hfit (by positivity)).trans_eq (mul_comm _ _)
  refine ⟨ha,by rwa [← hslopeEq],by rwa [← hslopeEq],hres,?_⟩
  have heq : eval zn Pn+center/delta = eval point Qn-
      (HiddenNative.quadA Qn*xi^2+eval zn (HiddenNative.quadB Qn)*xi+eval zn gn-center/delta) := by
    have hh := HiddenNative.eval_quad Qn hQ zn xi
    simp only [gn,map_sub] at hh ⊢
    linear_combination -hh
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add hval hres)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
