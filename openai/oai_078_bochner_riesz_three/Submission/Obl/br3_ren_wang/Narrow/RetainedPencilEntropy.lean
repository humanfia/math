-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/RetainedPencilEntropy.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/RetainedPencilEntropy.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.PointEntropy

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open Submission.Obl.br3_rw_regularize (blockGrid)

local instance retainedPairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

local instance retainedTripleMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass ((IΩ P T × IΩ P T) × IΩ P T) :=
  Prod.instMeasurableSingletonClass

private theorem fiber_mass_injective {Ω K : Type*} [Fintype Ω]
    (p : Ω → ℝ) (L : Ω → K) (hL : Function.Injective L) (ω : Ω) :
    fiberMass p L (L ω) = p ω := by
  classical
  simpa [fiberMass] using Submission.Lib.BR3PacketCut.fiberMass_injective_label
    p (fun v : Ω => v) L hL ω

/-- The full original point and line labels identify an incidence. -/
theorem incidence_labels_injective {P : Finset Plane} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] :
    Function.Injective (fun ω : IΩ P T => (pointLab P T ω, lineLab P T ω)) := by
  intro u v h
  apply Subtype.ext
  apply Prod.ext
  · exact (lab_eq_iff (fun ω : IΩ P T => ω.1.1) u v).mp (congrArg Prod.fst h)
  · exact (lab_eq_iff (fun ω : IΩ P T => ω.1.2) u v).mp (congrArg Prod.snd h)

/-- Every dominated retained law keeps the original full pencil entropy
up to `log K`; the retained point marginal need not be uniform. -/
theorem retained_full_pencil_entropy {P : Finset Plane} {T : Plane → Finset Plane}
    {m : ℕ} [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m) (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m) :
    Real.log (m : ℝ) - Real.log K ≤
      conditional (tableMeasure q) (lineLab P T) (pointLab P T) ∧
    conditional (tableMeasure q) (lineLab P T) (pointLab P T) ≤ Real.log (m : ℝ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hb := conditional_bounds_of_uniform_atoms
    (fun _ : IΩ P T => unif P m) q (fun _ => (unif_pos hP hm).le) hq
    (sum_unif hP hm hT) hq1 hK (one_div_pos.mpr hm') hdom
    (lineLab P T) (pointLab P T) (fun ω _ => by
      rw [fiber_mass_injective _ _ incidence_labels_injective, point_fiber_mass hT]
      field_simp [(unif_pos hP hm).ne'])
  simpa only [one_div, Real.log_inv, neg_neg] using hb

/-- The original coarse pencil atom is reciprocal to its actual
occupied-prefix count, with the original point kept as parent. -/
theorem Source.pencil_prefix_atom {ρ η s d : ℝ} {N n k : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    (hk : k ≤ n) {x₀ : Plane} (hx₀ : x₀ ∈ P) (ω : IΩ P T) :
    fiberMass (fun _ => unif P m)
        (fun v => (pointLab P T v, pencilLabel (blockGrid N k) P T v))
        (pointLab P T ω, pencilLabel (blockGrid N k) P T ω) /
      fiberMass (fun _ => unif P m) (pointLab P T) (pointLab P T ω) =
        1 / (((T x₀).image (blockGrid N k)).card : ℝ) := by
  classical
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr h.cfg.2.2.2.2.1
  have hu := unif_pos h.cfg.1 h.cfg.2.2.2.2.1
  have hω := mem_incPairs.mp ω.2
  let r := ((T ω.1.1).filter (fun v => blockGrid N k v = blockGrid N k ω.1.2)).card
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr
    (card_pos.mpr ⟨ω.1.2, mem_filter.mpr ⟨hω.2, rfl⟩⟩)
  have hprod : (m : ℝ) = (((T x₀).image (blockGrid N k)).card : ℝ) * r := by
    obtain ⟨l₀, hl₀⟩ : (T x₀).Nonempty :=
      card_pos.mp (by rw [hT _ hx₀]; exact h.cfg.2.2.2.2.1)
    have he := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
      (T x₀) (blockGrid N k) l₀ hl₀
      (fun l hl => h.pencil_regular k hk x₀ hx₀ x₀ hx₀ l hl l₀ hl₀)
    rw [hT _ hx₀] at he
    change m = ((T x₀).image (blockGrid N k)).card *
      ((T x₀).filter (fun v => blockGrid N k v = blockGrid N k l₀)).card at he
    rw [h.pencil_regular k hk x₀ hx₀ ω.1.1 hω.1 l₀ hl₀ ω.1.2 hω.2] at he
    exact_mod_cast he
  have hswap := Submission.Lib.BR3PacketCut.fiberMass_injective_label
    (fun _ : IΩ P T => unif P m)
    (fun v => (pencilLabel (blockGrid N k) P T v, pointLab P T v))
    Prod.swap Prod.swap_injective (pencilLabel (blockGrid N k) P T ω, pointLab P T ω)
  simp only [Function.comp_def, Prod.swap_prod_mk] at hswap
  rw [hswap, pencil_point_fiber_mass, point_fiber_mass hT]
  change (r : ℝ) * unif P m / ((m : ℝ) * unif P m) = _
  rw [hprod]
  field_simp

/-- Coarse ORIGINAL pencil entropy remains controlled after any
dominated pruning of incidences. -/
theorem Source.retained_pencil_entropy {ρ η s d K : ℝ} {N n k : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    (hk : k ≤ n) {x₀ : Plane} (hx₀ : x₀ ∈ P)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m) :
    Real.log (((T x₀).image (blockGrid N k)).card : ℝ) - Real.log K ≤
      conditional (tableMeasure q) (pencilLabel (blockGrid N k) P T) (pointLab P T) ∧
    conditional (tableMeasure q) (pencilLabel (blockGrid N k) P T) (pointLab P T) ≤
      Real.log (((T x₀).image (blockGrid N k)).card : ℝ) := by
  have hm := h.cfg.2.2.2.2.1
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  have hF : (0 : ℝ) < ((T x₀).image (blockGrid N k)).card :=
    Nat.cast_pos.mpr ((card_pos.mp (by rw [hT _ hx₀]; exact hm)).image _).card_pos
  have he := conditional_bounds_of_uniform_atoms
    (fun _ : IΩ P T => unif P m) q (fun _ => (unif_pos h.cfg.1 hm).le) hq
    (sum_unif h.cfg.1 hm hT) hq1 hK (one_div_pos.mpr hF) hdom
    (pencilLabel (blockGrid N k) P T) (pointLab P T)
    (fun ω _ => h.pencil_prefix_atom hk hx₀ ω)
  simpa only [one_div, Real.log_inv, neg_neg] using he

end Submission.Obl.br3_ren_wang.Narrow
