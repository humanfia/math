import Submission.Obl.k4_profile_adapted_degree_reduction.HiddenBinCellLists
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

/-- Before selecting any fixed potential window, choose the actual native
BASE mesh so that every such window has a short original hidden-bin list
in each base cell. The hidden bin is at the given original observation
width, and the base cells are exactly those of the source strip caps. -/
theorem AtlasData.Valid.exists_native_hidden_list_mesh
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂)
    {width windowSlack : ℝ} (hw : 0 < width) (hs : 0 ≤ windowSlack) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ (Source : Set Ev) (center : ℝ), Source ⊆ d.F₂ a →
        (∀ p ∈ Source, |eval (graphPoint p.1 p.2) (R (d.Χ a))-
          eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-center| ≤ windowSlack*width) →
        ∃ lists : (Fin 3 → ℤ) → Finset ℤ,
          (∀ state, ((lists state).card : ℝ) ≤ 16*(1+(2*Nk^α+windowSlack+2)^2)) ∧
          ∀ p ∈ Source, ⌊B (γ (d.Χ a))*graphPoint p.1 p.2 3/width⌋ ∈
            lists (d.nativeCell T j γ B width mesh a p) := by
  let Fr := d.frameOf T j a
  let Qn := Fr.normTest 1 (R (d.Χ a))
  let Pn := NormalizedPotentialTests.normPotential Fr (d.P₂ a)
  have hκ : 0 < Nk^α := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _
  have hq : Fr.q ≠ 0 := by dsimp [Fr,AtlasData.frameOf]; positivity
  have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
  have hD : IsUnit Fr.D.det := isUnit_iff_ne_zero.mpr hchart.1
  have hQdeg : Qn.totalDegree ≤ 2 :=
    (Fr.totalDegree_normTest_le 1 _).trans hchart.2.2.2.2.1
  obtain ⟨meshMax,hmMax,hmesh⟩ := exists_hidden_bin_cell_mesh Qn hQdeg Pn
    (2*Nk^α) (2*Nk^Mf) (Nk^α) windowSlack hκ hs hw (hB _)
  refine ⟨meshMax,hmMax,?_⟩
  intro mesh hm hsmall Source center hSource hfit
  have hbase p (hp : p ∈ Source) : ∀ i, |NativeBaseLines.base Fr p i| ≤ 2*Nk^α := by
    have hh := (hd.native_event_bounds hN (fun w => (hB w).le) hα hj a p (hSource hp)).2.2.2
    change ∀ i, |TrajectoryPlaneTemplates.nativeBase Fr p.1 ((p.2-Fr.t₀)/Fr.q) i| ≤ 2*Nk^α at hh
    rw [PacketBaseDiameter.nativeBase_eq_baseAt Fr hq p.1 p.2] at hh
    exact hh
  have hregular p (hp : p ∈ Source) : B (γ (d.Χ a))/Nk^α ≤
      |eval (Fin.snoc (fun i => NativeBaseLines.base Fr p i) (graphPoint p.1 p.2 3))
        (pderiv (3 : Fin 4) Qn)| := by
    have hinc := hchart.2.2.2.2.2.2.2.2.2.2.1 p (hSource hp)
    simp only [Qn,Fr.pderiv_normTest,NativeBaseLines.eval_native_test Fr hq hD]
    simpa only [x,xp,graphPoint] using hinc.2.2.2
  have hfit' p (hp : p ∈ Source) :
      |eval (Fin.snoc (fun i => NativeBaseLines.base Fr p i) (graphPoint p.1 p.2 3)) Qn-
        eval (fun i => NativeBaseLines.base Fr p i) Pn-center| ≤ windowSlack*width := by
    rw [NativeBaseLines.eval_native_test Fr hq hD,NativeBaseLines.eval_native_potential Fr hq hD]
    exact hfit p hp
  obtain ⟨lists,hcard,hknown⟩ := hmesh mesh hm hsmall
    (fun p : Ev => fun i => NativeBaseLines.base Fr p i)
    (fun p : Ev => graphPoint p.1 p.2 3) Source center hbase
    (fun p hp => hd.original_hidden_event_bound hj a p (hSource hp)) hregular hfit'
  refine ⟨lists,hcard,?_⟩
  intro p hp
  rw [d.nativeCell_eq_baseLineCode]
  exact hknown p hp

end
end Submission.Obl.k4_profile_adapted_degree_reduction
