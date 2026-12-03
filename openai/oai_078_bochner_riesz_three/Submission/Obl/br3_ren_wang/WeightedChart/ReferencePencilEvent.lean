-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/ReferencePencilEvent.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.PencilProfileCaps
import Submission.Obl.br3_ren_wang.WeightedChart.LongRowBudgets
import Submission.Obl.br3_ren_wang.WeightedChart.ActualRectangles

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open SupercriticalChart.Chart
open scoped Classical

/-- Retained rows, viewed on the ORIGINAL incidence space. -/
noncomputable def retainedAtoms (P : Finset Plane) (T W : Plane → Finset Plane) :
    Finset (IΩ P T) := univ.filter (fun ω => ω.1.2 ∈ W ω.1.1)

/-- Literal old-event cardinality is the sum of the actual retained rows. -/
theorem card_retainedAtoms {P : Finset Plane} {T W : Plane → Finset Plane}
    (hW : ∀ x ∈ P, W x ⊆ T x) :
    ((retainedAtoms P T W).card : ℝ) = ∑ x ∈ P, ((W x).card : ℝ) := by
  have h := sum_IΩ (P := P) (T := T) (fun x l => if l ∈ W x then (1 : ℝ) else 0)
  have he : ((retainedAtoms P T W).card : ℝ) =
      ∑ ω : IΩ P T, if ω.1.2 ∈ W ω.1.1 then (1 : ℝ) else 0 := by
    simp only [retainedAtoms, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [he, h]
  apply sum_congr rfl
  intro x hx
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext l
  simp only [mem_filter]
  exact ⟨fun hl => hl.2, fun hl => ⟨hW x hx hl, hl⟩⟩

/-- A canonical old tube fiber is exactly the original retained tubeAtoms
set. The finite label representatives do not change a single incidence. -/
theorem retainedAtoms_tube_fiber
    {N a₀ k : ℕ} (P : Finset Plane) (T W : Plane → Finset Plane)
    [Nonempty (IΩ P T)] (ω : IΩ P T) :
    (retainedAtoms P T W).filter (fun v => tubeObservation N a₀ k P T v = tubeObservation N a₀ k P T ω) =
      tubeAtoms N a₀ k P T W (tubeKey N a₀ k P ω.1.1 ω.1.2) := by
  ext v
  simp only [retainedAtoms, tubeAtoms, mem_filter, mem_univ, true_and,
    tubeObservation, lab_eq_iff]

/-- Actual long original tube rows give one LARGE reference event whose
conditional angular caps realize every TRUE original pencil tail prefix.
There is no individual tube probability floor or extra population loss. -/
theorem exists_large_reference_pencil_caps_of_matched_tail
    {N n a₀ k J t : ℕ} {ρ σ η s d β A θ : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane} [Nonempty (IΩ P T)]
    (src : Supercritical.RegularSource ρ η s d N n P m T)
    (hN : 0 < N) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hβ : 0 ≤ β) (hA : 1 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hchart : ρ / (4 * twidth N a₀ k) ≤ σ) (hσt : σ ≤ mesh J t)
    (hscale : mesh N n ≤ ρ / 4) (hk : k ≤ n) (hwidth : ρ ≤ twidth N a₀ k)
    (htail : ∀ x ∈ P, ∀ j ≤ t, 2 ≤ J * j →
      (((T x).image (blockGrid N k)).card : ℝ) ≤
        A * (mesh N (pencilParentLevel N k J j - k)) ^ β *
          ((T x).image (blockGrid N (pencilParentLevel N k J j))).card) :
    ∃ G : Finset (IΩ P T),
      (1 - 7 * θ) * ((P.card : ℝ) * m) ≤ G.card ∧
      ∀ b ∈ G.image (tubeObservation N a₀ k P T), ∀ j ≤ t, ∀ y ζ : Plane,
        (((G.filter (fun ω => tubeObservation N a₀ k P T ω = b)).filter
          (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y ∧
            dist (chartLn N a₀ k σ P ω.1.1 ω.1.2) ζ ≤ 2 * mesh J j)).card : ℝ) ≤
          ((28 * A / θ) * ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β) *
            (((G.filter (fun ω => tubeObservation N a₀ k P T ω = b)).filter
              (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y)).card : ℝ) := by
  obtain ⟨μ, F, hpop⟩ := actual_pencil_populations src
  obtain ⟨hμk, hFk, hprodk, hcountk, hcellk⟩ := hpop k hk
  have hinc := fun x hx l hl => (src.cfg.2.2.2.2.2 x hx).2.2.2.2 l hl
  have hbox := fun x hx => (src.cfg.2.1 x hx).1
  obtain ⟨μmin, hμmin, hfloor, hret⟩ :=
    longRows_power_retention N a₀ k P T T (fun _ _ => Subset.rfl) hbox hθ hinc hwidth hμk hprodk
      (fun x hx l hl => hcellk x hx _ (mem_image_of_mem _ hl)) hcountk
  let W := longRows N a₀ k P T μmin
  have hW : ∀ x ∈ P, W x ⊆ T x := fun x _ => longRows_subset μmin x
  let G := retainedAtoms P T W
  refine ⟨G, ?_, ?_⟩
  · rw [card_retainedAtoms hW]
    have hT : (∑ x ∈ P, ((T x).card : ℝ)) = (P.card : ℝ) * m := by
      calc
        _ = ∑ _x ∈ P, (m : ℝ) := sum_congr rfl (by
          intro x hx
          exact_mod_cast (src.cfg.2.2.2.2.2 x hx).1)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    rw [hT] at hret
    dsimp only [W] at *
    linarith only [hret]
  · intro b hb j hj y ζ
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hb
    change (((G.filter (fun v => tubeObservation N a₀ k P T v = tubeObservation N a₀ k P T ω)).filter _).card : ℝ) ≤ _
    rw [show G.filter (fun v => tubeObservation N a₀ k P T v = tubeObservation N a₀ k P T ω) =
      tubeAtoms N a₀ k P T W (tubeKey N a₀ k P ω.1.1 ω.1.2) from retainedAtoms_tube_fiber P T W ω]
    have hσj := hσt.trans (mesh_mono J hj)
    apply actual_pencil_profile_ball_cap_all hN hρ hσ hβ hA hθ hθ1 P T W μ F m μmin
      hμmin hW hbox hinc hchart hσj hscale hk
      (fun u hu => ⟨(hpop u hu).2.1, (hpop u hu).2.2.1, (hpop u hu).2.2.2.2⟩) hfloor
    · intro hbits
      let u := pencilParentLevel N k J j
      have hgeom := pencilParentLevel_geometry (k := k) hN hbits
      have hhorizon := pencilParentLevel_fine_horizon hN hbits hρ hchart hσj hscale
      have hun : u ≤ n := by dsimp only [u]; omega
      obtain ⟨x, hx⟩ := src.cfg.1
      have hh := htail x hx j hj hbits
      rw [hcountk x hx, (hpop u hun).2.2.2.1 x hx] at hh
      exact hh
    · intro x hx l hl he
      rw [← he]
      exact rowIn_longRows hl

/-- Actual long original tube rows give one LARGE reference event whose
conditional angular caps realize every TRUE original pencil tail prefix.
There is no individual tube probability floor or extra population loss. -/
theorem exists_large_reference_pencil_caps
    {N n a₀ k J t : ℕ} {ρ σ η s d β A θ : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane} [Nonempty (IΩ P T)]
    (src : Supercritical.RegularSource ρ η s d N n P m T)
    (hN : 0 < N) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hβ : 0 ≤ β) (hA : 1 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hchart : ρ / (4 * twidth N a₀ k) ≤ σ) (hσt : σ ≤ mesh J t)
    (hscale : mesh N n ≤ ρ / 4) (hk : k ≤ n) (hwidth : ρ ≤ twidth N a₀ k)
    (htail : ∀ x ∈ P, ∀ u : ℕ, k ≤ u → a₀ + u ≤ n →
      (((T x).image (blockGrid N k)).card : ℝ) ≤
        A * (mesh N (u - k)) ^ β * ((T x).image (blockGrid N u)).card) :
    ∃ G : Finset (IΩ P T),
      (1 - 7 * θ) * ((P.card : ℝ) * m) ≤ G.card ∧
      ∀ b ∈ G.image (tubeObservation N a₀ k P T), ∀ j ≤ t, ∀ y ζ : Plane,
        (((G.filter (fun ω => tubeObservation N a₀ k P T ω = b)).filter
          (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y ∧
            dist (chartLn N a₀ k σ P ω.1.1 ω.1.2) ζ ≤ 2 * mesh J j)).card : ℝ) ≤
          ((28 * A / θ) * ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β) *
            (((G.filter (fun ω => tubeObservation N a₀ k P T ω = b)).filter
              (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y)).card : ℝ) := by
  apply exists_large_reference_pencil_caps_of_matched_tail src hN hρ hσ hβ hA hθ hθ1
    hchart hσt hscale hk hwidth
  intro x hx j hj hbits
  have hgeom := pencilParentLevel_geometry (k := k) hN hbits
  have hhorizon := pencilParentLevel_fine_horizon hN hbits hρ hchart
    (hσt.trans (mesh_mono J hj)) hscale
  exact htail x hx (pencilParentLevel N k J j) hgeom.1 hhorizon.2.le

end Submission.Obl.br3_ren_wang.WeightedChart
