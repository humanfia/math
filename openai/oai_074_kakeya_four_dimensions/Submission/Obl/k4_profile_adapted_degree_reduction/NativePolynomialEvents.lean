import Submission.Obl.k4_profile_adapted_degree_reduction.NativeBaseLines
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeAtlas
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGroupSources

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas

noncomputable section

namespace NativeBaseLines

/-- The continuous native base and the ORIGINAL hidden coordinate are
exactly the point on the actual normalized original trajectory. -/
theorem snoc_base_hidden (Fr : Frame) (hq : Fr.q ≠ 0) (p : Ev) :
    Fin.snoc (fun i => base Fr p i) (graphPoint p.1 p.2 3) =
      graphPoint (Fr.normTraj p.1) ((p.2-Fr.t₀)/Fr.q) := by
  have hb := PacketBaseDiameter.nativeBase_eq_baseAt Fr hq p.1 p.2
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Fin.snoc_last]
    exact (Fr.graphPoint_normTraj_three hq p.1 p.2).symm
  · simp only [Fin.snoc_castSucc]
    exact (congrFun hb k).symm

theorem eval_native_test (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det) (R : Po) (p : Ev) :
    eval (Fin.snoc (fun i => base Fr p i) (graphPoint p.1 p.2 3)) (Fr.normTest 1 R) =
      eval (graphPoint p.1 p.2) R := by
  rw [snoc_base_hidden Fr hq p,Fr.eval_normTest hq,Fr.denormTraj_normTraj hq hD]
  have ht : Fr.t₀+Fr.q*((p.2-Fr.t₀)/Fr.q) = p.2 := by field_simp; ring
  rw [ht]
  simp

theorem eval_native_potential (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    (P : MvPolynomial (Fin 3) ℝ) (p : Ev) :
    eval (fun i => base Fr p i) (NormalizedPotentialTests.normPotential Fr P) =
      eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) P := by
  have he := NormalizedPotentialTests.eval_normPotential Fr hq hD P p.1 ((p.2-Fr.t₀)/Fr.q)
  have ht : Fr.t₀+Fr.q*((p.2-Fr.t₀)/Fr.q) = p.2 := by field_simp; ring
  rw [ht] at he
  change eval (TrajectoryPlaneTemplates.nativeBase Fr p.1 ((p.2-Fr.t₀)/Fr.q)) _ = _ at he
  rw [PacketBaseDiameter.nativeBase_eq_baseAt Fr hq p.1 p.2] at he
  exact he

end NativeBaseLines

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The displayed format bounds give a finite hidden box for all actual
source events. This bound determines only how fine to choose the grid. -/
theorem AtlasData.Valid.original_hidden_event_bound
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) (p : Ev) (hp : p ∈ d.F₂ a) :
    |graphPoint p.1 p.2 3| ≤ 2*Nk^Mf := by
  have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
  have hinc := hchart.2.2.2.2.2.2.2.2.2.2.1 p hp
  have hcoeff := (hchart.2.2.2.2.2.2.2.2.2.1 p.1 hinc.2.1).2.1
  have ht := hinc.2.2.1
  change p.2 ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
    (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) at ht
  have ht0 : 0 ≤ p.2 := (div_nonneg (Nat.cast_nonneg _) (by positivity)).trans ht.1
  have ht1 : p.2 ≤ 1 := ht.2.trans ((div_le_one (by positivity : 0 < (2 : ℝ)^T d.i)).mpr (by
    exact_mod_cast Nat.succ_le_of_lt (hj a)))
  have htAbs : |p.2| ≤ 1 := by rwa [abs_of_nonneg ht0]
  change |p.1.2 2+p.2*p.1.2 5| ≤ 2*Nk^Mf
  calc
    _ ≤ |p.1.2 2|+|p.2| * |p.1.2 5| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ Nk^Mf+1*Nk^Mf := add_le_add (hcoeff 2) (mul_le_mul htAbs (hcoeff 5) (abs_nonneg _) (by norm_num))
    _ = _ := by ring

/-- Literal whole original chart bounds transfer to the same normalized
quadratic at actual source events, including BOTH hidden derivatives. -/
theorem AtlasData.Valid.native_polynomial_event_bounds
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) (p : Ev) (hp : p ∈ d.F₂ a) :
    let Fr := d.frameOf T j a
    let v := Fin.snoc (fun i => NativeBaseLines.base Fr p i) (graphPoint p.1 p.2 3)
    let Qn := Fr.normTest 1 (R (d.Χ a))
    |eval v Qn| ≤ Nk^α*δ Nk (r d.i) ∧
      |eval v (pderiv (3 : Fin 4) Qn)| ≤ Nk^α*B (γ (d.Χ a)) ∧
      |eval v (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) Qn))| ≤
        Nk^α*(B (γ (d.Χ a)))^2/δ Nk (r d.i) := by
  dsimp only
  have hq : (d.frameOf T j a).q ≠ 0 := by dsimp [AtlasData.frameOf]; positivity
  have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
  have hD : IsUnit (d.frameOf T j a).D.det := isUnit_iff_ne_zero.mpr hchart.1
  have hinc := hchart.2.2.2.2.2.2.2.2.2.2.1 p hp
  have hb := (hchart.2.2.2.2.2.2.2.2.2.1 p.1 hinc.2.1).2.2 p.2 hinc.2.2.1
  simp only [(d.frameOf T j a).pderiv_normTest,NativeBaseLines.eval_native_test _ hq hD]
  simpa only [x,xp,graphPoint] using hb.2

/-- The actual own-intercept error is unchanged in native base coordinates. -/
theorem AtlasData.Valid.native_own_intercept_event_fit
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) (p : Ev) (hp : p ∈ d.F₂ a) :
    |eval (graphPoint p.1 p.2) (R (d.Χ a))-
      eval (fun i => NativeBaseLines.base (d.frameOf T j a) p i)
        (NormalizedPotentialTests.normPotential (d.frameOf T j a) (d.P₂ a))-
      Submission.Lib.K4PotentialGroupSources.OwnInterceptMenus.intercept
        (R (d.Χ a)) (d.P₂ a) (d.frameOf T j a).t₀ p.1| ≤ d.originalFitError Nk r T α e := by
  have hq : (d.frameOf T j a).q ≠ 0 := by dsimp [AtlasData.frameOf]; positivity
  have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
  have hD : IsUnit (d.frameOf T j a).D.det := isUnit_iff_ne_zero.mpr hchart.1
  have hinc := hchart.2.2.2.2.2.2.2.2.2.2.1 p hp
  rw [NativeBaseLines.eval_native_potential _ hq hD]
  apply hd.own_intercept_fit hj a p.1 hinc.2.1 p.2
  rw [d.stripParent_end]
  exact hinc.2.2.1

end
end Submission.Obl.k4_profile_adapted_degree_reduction
