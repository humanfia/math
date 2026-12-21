import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankCharts

/-! Assemble the literal class/plank charts into one finite geometric family. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4XInterface
open Submission.Lib.K4ChartLifting (Frame Trajectory)
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence originalPlankFrame)

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Geometry returned by the actual T1 family, with its whole formatted priorities. -/
structure ClassPlankGeometry {W : ℕ} (p : OriginalPath W) (a : AtlasData p)
    (width : ℝ) (D : ℕ) (v : Fin a.n) (code : ℤ) where
  n : ℕ
  plank : Fin n → PhysicalPlank D
  center : Fin n → Plane
  speed : Fin n → Plane
  matrix : Fin n → Matrix (Fin 2) (Fin 2) ℝ
  det_ne : ∀ j, (matrix j).det ≠ 0
  center_bound : ∀ j, ‖center j‖ + ‖speed j‖ ≤ 2
  matrix_bound : ∀ j, (∑ i : Fin 2, ∑ k : Fin 2,
    (|matrix j i k| + |(matrix j)⁻¹ i k|)) ≤ 32 * (D : ℝ)
  entries_bound : ∀ j, (∑ i : Fin 2, ∑ k : Fin 2, |matrix j i k|) ≤ 16
  fits : ∀ j l, l ∈ plankClassAssignment a v width code
      (originalPlankFrame p (a.original v)) plank j → ∀ t ∈ Icc (0 : ℝ) 1,
    ‖Matrix.toEuclideanLin (matrix j)⁻¹
      (nativePlankStart (originalPlankFrame p (a.original v)) l +
        t • nativePlankSpeed (originalPlankFrame p (a.original v)) l - center j - t • speed j)‖ ≤ 2

abbrev ClassPlankLabel {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {width : ℝ} {D : ℕ}
    (Sl : Finset (Fin a.n × ℤ)) (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2) :=
  (l : Sl) × Fin (family l).n

def classPlankAssignment {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {width : ℝ} {D : ℕ}
    {Sl : Finset (Fin a.n × ℤ)} (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)
    (i : ClassPlankLabel Sl family) : Set Trajectory :=
  plankClassAssignment a i.1.val.1 width i.1.val.2
    (originalPlankFrame p (a.original i.1.val.1)) (family i.1).plank i.2

def classPlankIncidences {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {width : ℝ} {D : ℕ}
    {Sl : Finset (Fin a.n × ℤ)} (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)
    (i : ClassPlankLabel Sl family) : Set Incidence :=
  plankClassIncidences a i.1.val.1 width i.1.val.2
    (originalPlankFrame p (a.original i.1.val.1)) (family i.1).plank i.2

theorem classPlankLabel_card {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {width N : ℝ} {D MC MP : ℕ}
    (hN : 0 ≤ N) {Sl : Finset (Fin a.n × ℤ)}
    (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)
    (hSl : (Sl.card : ℝ) ≤ N ^ MC) (hn : ∀ l, ((family l).n : ℝ) ≤ N ^ MP) :
    (Fintype.card (ClassPlankLabel Sl family) : ℝ) ≤ N ^ (MC + MP) := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Nat.cast_sum]
  calc _ ≤ ∑ _l : Sl, N ^ MP := Finset.sum_le_sum (fun l _ => hn l)
       _ = (Sl.card : ℝ) * N ^ MP := by simp
       _ ≤ N ^ MC * N ^ MP := mul_le_mul_of_nonneg_right hSl (pow_nonneg hN _)
       _ = _ := (pow_add _ _ _).symm

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)
    {width : ℝ} {D : ℕ} {Sl : Finset (Fin a.n × ℤ)}
    (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)

include ha in
theorem classPlankAssignment_disjoint (i j : ClassPlankLabel Sl family) (hne : i ≠ j)
    (hw : p.world (a.original i.1.val.1) = p.world (a.original j.1.val.1))
    (hb : p.bin (a.original i.1.val.1) = p.bin (a.original j.1.val.1)) :
    Disjoint (classPlankAssignment family i) (classPlankAssignment family j) := by
  classical
  rcases i with ⟨l,i⟩
  rcases j with ⟨l',j⟩
  by_cases hl : l = l'
  · subst l'
    have hij : i ≠ j := by intro heq; subst j; exact hne rfl
    exact (firstAssignment_disjoint
      (fun k => ((family l).plank k).fitSet
        (nativePlankStart (originalPlankFrame p (a.original l.val.1)))
        (nativePlankSpeed (originalPlankFrame p (a.original l.val.1)))) hij).mono
      (fun _ hx => hx.2) (fun _ hx => hx.2)
  · by_cases hv : l.val.1 = l'.val.1
    · apply disjoint_left.mpr
      intro x hx hy
      have hi : a.interceptCode l.val.1 width x = l.val.2 := hx.1.2
      have hj : a.interceptCode l'.val.1 width x = l'.val.2 := hy.1.2
      have hc : l.val.2 = l'.val.2 := hi.symm.trans (hv ▸ hj)
      apply hl
      exact Subtype.ext (Prod.ext hv hc)
    · exact (ha.2.2.2.2.2.2.1 _ _ hv hw hb).mono
        (fun _ hx => hx.1.1) (fun _ hx => hx.1.1)

include ha in
theorem classPlankAssignment_measurable (i : ClassPlankLabel Sl family) :
    MeasurableSet (classPlankAssignment family i) :=
  measurableSet_plankClassAssignment ha _ _ _ _ _ _

include ha in
theorem classPlankIncidences_measurable (i : ClassPlankLabel Sl family) :
    MeasurableSet (classPlankIncidences family i) :=
  measurableSet_plankClassIncidences ha _ _ _ _ _ _

include hp ha in
/-- Every chart in the actual finite family retains its original clock and residual.
The format exponent precedes all observation precision choices. -/
theorem classPlankFamily_charts (hN : 2 ≤ N) (hσ : σ ≤ 1) (hw : 0 < width)
    {MT MH MP : ℕ} (hT : (2 : ℝ) ^ p.T a.level ≤ N ^ MT)
    (hmesh : (D : ℝ) ≤ N ^ MH) (hn : ∀ l, ((family l).n : ℝ) ≤ N ^ MP)
    {κout : ℝ} (hslack : N ^ α ≤ κout) (hsize : 64 * p.κ ^ 2 ≤ κout)
    (hB : ∀ w, 0 < B w) (i : ClassPlankLabel Sl family) :
    let F := originalPlankFrame p (a.original i.1.val.1)
    gchart N (plankOutputExponent Mp Mf MT MH MP) (max Df 2) κout (p.T a.level)
      (p.bin (a.original i.1.val.1) : ℝ) (p.r a.level) (B (p.world (a.original i.1.val.1)))
      (Ev (p.world (a.original i.1.val.1)))
      (F.liftCenter ((family i.1).center i.2) ((family i.1).speed i.2))
      (F.liftSpeed ((family i.1).speed i.2)) (F.D * (family i.1).matrix i.2)
      (p.test (a.original i.1.val.1)) (classPlankAssignment family i) (classPlankIncidences family i) True := by
  exact chart_of_actual_class_plank hp ha hN hσ hT _ hw _ _ _ hmesh (hn i.1)
    _ _ _ ((family i.1).det_ne i.2) ((family i.1).center_bound i.2)
    ((family i.1).matrix_bound i.2) ((family i.1).entries_bound i.2)
    ((family i.1).fits i.2) hslack hsize (hB _)

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
