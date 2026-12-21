import Submission.Obl.k4_profile_adapted_degree_reduction.OccupiedNativeCells
import Submission.Obl.k4_profile_adapted_degree_reduction.OccupiedJointCells
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeObservation
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupLinePriors
import Submission.Lib.K4OriginalGeometricReference.PotentialGroups

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4PotentialStripAtlas

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1200000 in
/-- Real coarse sources, real unchanged priors and real current cell
breadth give the total positive-group count in an actual original joint
census. No per-group volume or normalized prior cap is assumed. -/
theorem AtlasData.Valid.native_positive_group_count
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂)
    [IsFiniteMeasure (ν (γ (d.Χ a)))] [IsFiniteMeasure (originalLaw ν E (γ (d.Χ a)))]
    (G : Finset ℤ) (coarseWidth aL mesh queryWidth stripWidth Cmk effFloor D : ℝ)
    (hmesh : 0 < mesh) (hstrip : 0 < stripWidth) (heff : 0 < effFloor)
    (hCmk : 0 ≤ Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    (V : G → Set Ev) (Λ : G → Set Ln)
    (hVm : ∀ g, MeasurableSet (V g)) (hΛm : ∀ g, MeasurableSet (Λ g))
    (hVS : ∀ g, V g ⊆ d.groupSource T j R γ hj (fun _ => True) H coarseWidth G (a,g))
    (hΛS : ∀ g, Λ g ⊆ d.groupLines T j R γ hj coarseWidth G (a,g))
    (hVL : ∀ g, V g ⊆ Prod.fst ⁻¹' Λ g)
    (hprior : ∀ g, (ENNReal.ofReal effFloor*ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹))*
      ν (γ (d.Χ a)) (Λ g) ≤ 2*originalLaw ν E (γ (d.Χ a)) (V g))
    {θ : ENNReal} (hθ : θ ≤ 1/1000)
    (hcap : ∀ g state (normal : P2) (offset : ℝ), ‖normal‖ = 1 →
      originalLaw ν E (γ (d.Χ a))
        ((V g ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state}) ∩
          {x | |inner ℝ normal (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a) x.1)-offset| ≤ stripWidth}) ≤
      θ*originalLaw ν E (γ (d.Χ a)) (V g ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state}))
    (catalogue : Finset CompactGridCensus.Code)
    (hcover : ∀ g p, p ∈ V g → CompactGridCensus.code mesh
      (NativeObservation.transform (d.frameOf T j a) (obs (B (γ (d.Χ a))) queryWidth p)) ∈ catalogue)
    (lists : CompactGridCensus.Code → Finset ℤ) (hD : 0 ≤ D)
    (hlists : ∀ state ∈ catalogue, ((lists state).card : ℝ) ≤ D)
    (hknown : ∀ g p, p ∈ V g → (g : ℤ) ∈ lists (CompactGridCensus.code mesh
      (NativeObservation.transform (d.frameOf T j a) (obs (B (γ (d.Χ a))) queryWidth p)))) :
    (Fintype.card {g : G // originalLaw ν E (γ (d.Χ a)) (V g) ≠ 0} : ℝ)*
      ((stripWidth^2/(1+4*Nk^α)^3/8)*(effFloor/4)^3) ≤
        (1000*Cmk)^2*D*((catalogue.card : ℝ)*mesh^3) := by
  classical
  let μ := originalLaw ν E (γ (d.Χ a))
  let Positive := {g : G // μ (V g) ≠ 0}
  let Query p := CompactGridCensus.code mesh
    (NativeObservation.transform (d.frameOf T j a) (obs (B (γ (d.Χ a))) queryWidth p))
  let cells (g : Positive) := OccupiedJointCells.used catalogue Query (V g.val)
  let positiveLists state : Finset Positive := Finset.univ.filter (fun g => (g.val : ℤ) ∈ lists state)
  let η := (stripWidth^2/(1+4*Nk^α)^3/8)*(effFloor/4)^3
  have hη : 0 < η := by dsimp [η]; positivity
  have hfill (g : Positive) : η ≤ ((cells g).card : ℝ)*(1000*Cmk)^2*mesh^3 := by
    obtain ⟨baseCells,hbase,hfloor⟩ := hd.exists_occupied_native_cells hN hB hα hj a
      (Λ g.val) (hΛm _) (fun l hl => (hΛS _ hl).1)
      (V g.val) (hVm _) (fun p hp => (hVS _ hp).2.1) (hVL _)
      hmesh hstrip heff.le hCmk hMK aL hθ (hcap _) g.property (hprior _)
    have hprojection p : (Query p).1 = d.nativeCell T j γ B aL mesh a p := by
      rw [show Query p = CompactGridCensus.code mesh
        (NativeObservation.transform (d.frameOf T j a) (obs (B (γ (d.Χ a))) queryWidth p)) from rfl,
        NativeObservation.query_code_eq,d.nativeCell_eq_baseLineCode]
    have hcard := OccupiedJointCells.base_card_le catalogue Query
      (d.nativeCell T j γ B aL mesh a) Prod.fst (V g.val) hprojection
      (hcover g.val) baseCells hbase
    exact hfloor.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)) (pow_nonneg hmesh.le 3))
  have hD' state (hs : state ∈ catalogue) : ((positiveLists state).card : ℝ) ≤ D := by
    have hc : (positiveLists state).card ≤ (lists state).card :=
      Finset.card_le_card_of_injOn (fun g : Positive => (g.val : ℤ))
        (fun g hg => (Finset.mem_filter.mp hg).2)
        (fun g _ g' _ he => Subtype.ext (Subtype.ext he))
    exact (by exact_mod_cast hc : ((positiveLists state).card : ℝ) ≤ ((lists state).card : ℝ)).trans (hlists state hs)
  have hcount := Submission.Lib.K4OriginalGeometricReference.potential_group_count_from_base_filling
    catalogue cells positiveLists hη (sq_nonneg _) hD hmesh
    (fun g => OccupiedJointCells.subset_catalogue _ _ _)
    (fun g state hs => by
      obtain ⟨hsc,p,hp,hps⟩ := (OccupiedJointCells.mem_used catalogue Query (V g.val) state).mp hs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hh := hknown g.val p hp
      change (g.val : ℤ) ∈ lists (Query p) at hh
      rwa [hps] at hh)
    hD' hfill le_rfl
  exact (le_div_iff₀ hη).mp hcount

end
end Submission.Obl.k4_profile_adapted_degree_reduction
