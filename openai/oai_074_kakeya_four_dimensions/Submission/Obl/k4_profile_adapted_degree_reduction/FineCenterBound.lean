import Submission.Obl.k4_profile_adapted_degree_reduction.NativePolynomialEvents

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- A fixed finite center bound is available before a fine source or its
center is selected. It is used ONLY to choose a uniform continuity mesh,
with no power loss in the analytic engine's conditioning parameter. -/
theorem AtlasData.Valid.exists_fine_center_bound
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂)
    {error : ℝ} (hError : 0 ≤ error) :
    ∃ centerBound : ℝ, 0 < centerBound ∧ ∀ (center : ℝ) (p : Ev), p ∈ d.F₂ a →
      |eval (graphPoint p.1 p.2) (R (d.Χ a))-
        eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-center| ≤ error →
      |center| ≤ centerBound := by
  let Fr := d.frameOf T j a
  let Qn := Fr.normTest 1 (R (d.Χ a))
  let Pn := NormalizedPotentialTests.normPotential Fr (d.P₂ a)
  let value (zw : (Fin 3 → ℝ) × ℝ) := eval (Fin.snoc zw.1 zw.2) Qn-eval zw.1 Pn
  let box : Set ((Fin 3 → ℝ) × ℝ) :=
    Icc (fun _ => -(2*Nk^α)) (fun _ => 2*Nk^α) ×ˢ Icc (-(2*Nk^Mf)) (2*Nk^Mf)
  have hc : Continuous value :=
    (Qn.continuous_eval.comp (by fun_prop)).sub (Pn.continuous_eval.comp continuous_fst)
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hbox.bddAbove_image hc.abs.continuousOn
  refine ⟨|M|+error+1,by positivity,?_⟩
  intro center p hp hfit
  have hq : Fr.q ≠ 0 := by dsimp [Fr,AtlasData.frameOf]; positivity
  have hD : IsUnit Fr.D.det := isUnit_iff_ne_zero.mpr (hd.2.2.2.2.2.2.2.2.1 a).2.1.1
  have hb := (hd.native_event_bounds hN hB hα hj a p hp).2.2.2
  change ∀ i, |TrajectoryPlaneTemplates.nativeBase Fr p.1 ((p.2-Fr.t₀)/Fr.q) i| ≤ 2*Nk^α at hb
  rw [PacketBaseDiameter.nativeBase_eq_baseAt Fr hq] at hb
  change ∀ i, |NativeBaseLines.base Fr p i| ≤ 2*Nk^α at hb
  have hhidden := hd.original_hidden_event_bound hj a p hp
  have hmem : ((fun i => NativeBaseLines.base Fr p i),graphPoint p.1 p.2 3) ∈ box :=
    ⟨⟨fun i => (abs_le.mp (hb i)).1,fun i => (abs_le.mp (hb i)).2⟩,abs_le.mp hhidden⟩
  have hval := hM (Set.mem_image_of_mem (fun zw => |value zw|) hmem)
  change |value ((fun i => NativeBaseLines.base Fr p i),graphPoint p.1 p.2 3)| ≤ M at hval
  dsimp only [value] at hval
  rw [NativeBaseLines.eval_native_test Fr hq hD,NativeBaseLines.eval_native_potential Fr hq hD] at hval
  have hh := abs_add_le
    (center-(eval (graphPoint p.1 p.2) (R (d.Χ a))-
      eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)))
    (eval (graphPoint p.1 p.2) (R (d.Χ a))-
      eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a))
  rw [sub_add_cancel,abs_sub_comm] at hh
  linarith [le_abs_self M]

end
end Submission.Obl.k4_profile_adapted_degree_reduction
