/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/TemplateNearbyMenus.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement
import Submission.Lib.K4PotentialStripAtlas.NearbyMidpointBins

namespace Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Narrowing
open Submission.Lib.K4ChartLifting Submission.Lib.K4VelocityStrips Submission.Lib.K4XInterface
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- A common native base point predicts the actual midpoint floor of a
whole trajectory, with only the explicit base and time error. -/
theorem packet_midpoint_bin_known_nearby (F : Frame) (l : Line) (t : ℝ)
    (x0 : Fin 3 → ℝ) (n : Plane) (β r δ : ℝ) (D E : ℕ)
    (hq : 0 < F.q) (hr : 0 < r) (ht : t ∈ Icc F.t₀ (F.t₀ + F.q))
    (hn : ‖n‖ = 1)
    (hvel : |inner ℝ (packetVelocity F.q F.D F.u l) n - β| ≤ (D : ℝ) * r)
    (hbase : ∀ j, |x0 j - PacketBaseDiameter.baseAt F l t j| ≤ δ)
    (hsmall : 2 * δ + δ * |β| ≤ (E : ℝ) * r) :
    ⌊inner ℝ (packetPosition F.D F.c F.u l (F.t₀ + F.q / 2)) n / r⌋ ∈
      midpointBinList r n β (x0 0) (WithLp.toLp 2 ![x0 1, x0 2]) (D + E) := by
  let τ := (t - F.t₀) / F.q
  have hτ : τ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [ht.1]) hq.le, (div_le_one hq).mpr (by linarith [ht.2])⟩
  have he : F.t₀ + F.q * τ = t := by dsimp [τ]; field_simp; ring
  have hY : ‖packetPosition F.D F.c F.u l t - WithLp.toLp 2 ![x0 1, x0 2]‖ ≤ 2 * δ := by
    have hh := Narrowing.euclidean_norm_le_sum_abs
      (packetPosition F.D F.c F.u l t - WithLp.toLp 2 ![x0 1, x0 2])
    apply hh.trans
    simp only [Fin.sum_univ_two, PiLp.sub_apply, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 := hbase (1 : Fin 3)
    have h1 := hbase (2 : Fin 3)
    change |x0 1 - packetPosition F.D F.c F.u l t 0| ≤ δ at h0
    change |x0 2 - packetPosition F.D F.c F.u l t 1| ≤ δ at h1
    rw [abs_sub_comm] at h0 h1
    linarith
  have hh := NearbyMidpointBins.midpoint_bin_mem_list_of_nearby_base
    (a := packetPosition F.D F.c F.u l F.t₀) (v := packetVelocity F.q F.D F.u l)
    (n := n) (β := β) (t := τ) (t0 := x0 0)
    (δY := 2 * δ) (δt := δ) (Y0 := WithLp.toLp 2 ![x0 1, x0 2])
    hr hτ hn hvel ?_ ?_ hsmall
  · rw [← packetPosition_affine, show F.t₀ + F.q * (1 / 2 : ℝ) = F.t₀ + F.q / 2 by ring] at hh
    exact hh
  · rw [← packetPosition_affine, he]
    exact hY
  · have hh := hbase (0 : Fin 3)
    change |x0 0 - τ| ≤ δ at hh
    rwa [abs_sub_comm]

open Classical in
def nearbyPlanes {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (S : Set Event) (b : α) : Finset (Fin codes.card) :=
  Finset.univ.filter (fun i => ∃ x ∈ (p b).incidences ∩ S,
    x.1 ∈ CoarsePlaneAssignments.assignment (nativeFrame (p b)) (P b) q slope (ε b) K (decode codes i))

end

end Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement
