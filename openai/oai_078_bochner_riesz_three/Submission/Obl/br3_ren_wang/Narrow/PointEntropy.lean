-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/PointEntropy.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/PointEntropy.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.RetainedEntropy
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Product
import Submission.Lib.BR3PacketCut.ConditionalCopies

/-!
The original point grid populations are uniform. Their exact conditional
entropies, and their bounds after pruning, use the original incidence
space throughout. No regularity of the retained rows is assumed.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open Submission.Obl.br3_rw_regularize (blockGrid)

local instance pointPairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

/-- A point prefix has its original population times the common pencil
population as its incidence mass. -/
theorem point_cell_fiber_mass {N k : ℕ} {P : Finset Plane}
    {T : Plane → Finset Plane} {m : ℕ} [Nonempty (IΩ P T)]
    (hT : ∀ x ∈ P, (T x).card = m) (ω : IΩ P T) :
    fiberMass (fun _ => unif P m) (cLab N k P T) (cLab N k P T ω) =
      ((P.filter (fun y => blockGrid N k y = blockGrid N k ω.1.1)).card : ℝ) *
        (m : ℝ) * unif P m := by
  rw [fiberMass_uniform (fun q => blockGrid N k q.1) (cLab N k P T)
    (fun u v => lab_eq_iff _ v u) ω, card_inc_cell hT]
  simp only [Nat.cast_mul]
  rfl

/-- Original point prefix atom masses are reciprocal occupied counts. -/
theorem Source.point_prefix_atom {ρ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    {k : ℕ} (hk : k ≤ n) (ω : IΩ P T) :
    fiberMass (fun _ => unif P m) (cLab N k P T) (cLab N k P T ω) =
      1 / (((P.image (blockGrid N k)).card : ℝ)) := by
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr h.cfg.2.2.2.2.1
  have hω := mem_incPairs.mp ω.2
  have he := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
    P (blockGrid N k) ω.1.1 hω.1 (fun x hx => h.point_regular k hk x hx ω.1.1 hω.1)
  change P.card = (P.image (blockGrid N k)).card *
    (P.filter (fun y => blockGrid N k y = blockGrid N k ω.1.1)).card at he
  have hr : (0 : ℝ) < (P.filter (fun y => blockGrid N k y = blockGrid N k ω.1.1)).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨ω.1.1, mem_filter.mpr ⟨hω.1, rfl⟩⟩)
  rw [point_cell_fiber_mass hT]
  unfold unif
  rw [he, Nat.cast_mul]
  field_simp

/-- Point prefix entropies are exactly the actual grid profile. -/
theorem Source.point_entropy {ρ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    {k : ℕ} (hk : k ≤ n) :
    entropy (incLaw P T m) (cLab N k P T) =
      Real.log (((P.image (blockGrid N k)).card : ℝ)) := by
  have hm := h.cfg.2.2.2.2.1
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  unfold incLaw
  rw [entropy_table_expectation _ (fun _ => (unif_pos h.cfg.1 hm).le)
    (sum_unif h.cfg.1 hm hT)]
  simp_rw [h.point_prefix_atom hk, one_div, Real.log_inv, mul_neg]
  rw [sum_neg_distrib, neg_neg, ← sum_mul, sum_unif h.cfg.1 hm hT, one_mul]

/-- Every original nested point conditional atom is the ratio of its
two actual occupied counts. -/
theorem Source.point_window_atom {ρ η s d : ℝ} {N n a b : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    (hab : a ≤ b) (hb : b ≤ n) (ω : IΩ P T) :
    fiberMass (fun _ => unif P m)
        (fun v => (cLab N a P T v, cLab N b P T v))
        (cLab N a P T ω, cLab N b P T ω) /
      fiberMass (fun _ => unif P m) (cLab N a P T) (cLab N a P T ω) =
        (((P.image (blockGrid N a)).card : ℝ)) /
          (((P.image (blockGrid N b)).card : ℝ)) := by
  have heq : (fun v : IΩ P T => (cLab N a P T v, cLab N b P T v)) =
      (fun z : IΩ P T => (cLab N a P T z, z)) ∘ cLab N b P T := by
    funext v
    exact Prod.ext (cLab_nested hab v) rfl
  have hinj : Function.Injective (fun z : IΩ P T => (cLab N a P T z, z)) :=
    fun _ _ he => congrArg Prod.snd he
  have hp := Submission.Lib.BR3PacketCut.fiberMass_injective_label
    (fun _ : IΩ P T => unif P m) (cLab N b P T)
    (fun z : IΩ P T => (cLab N a P T z, z)) hinj (cLab N b P T ω)
  rw [← heq] at hp
  rw [← cLab_nested hab ω] at hp
  rw [hp, h.point_prefix_atom hb, h.point_prefix_atom (hab.trans hb)]
  simp only [one_div, div_inv_eq_mul]
  ring

/-- Every retained probability dominated by `K` times the original law
keeps the original point-window entropy to within `log K`. -/
theorem Source.retained_point_window_entropy {ρ η s d K : ℝ} {N n a b : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    (hab : a ≤ b) (hb : b ≤ n) (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) (hK : 0 < K)
    (hdom : ∀ ω, q ω ≤ K * unif P m) :
    Real.log (((P.image (blockGrid N b)).card : ℝ)) -
        Real.log (((P.image (blockGrid N a)).card : ℝ)) - Real.log K ≤
      conditional (tableMeasure q) (cLab N b P T) (cLab N a P T) ∧
    conditional (tableMeasure q) (cLab N b P T) (cLab N a P T) ≤
      Real.log (((P.image (blockGrid N b)).card : ℝ)) -
        Real.log (((P.image (blockGrid N a)).card : ℝ)) := by
  have hm := h.cfg.2.2.2.2.1
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  have hA : (0 : ℝ) < (P.image (blockGrid N a)).card :=
    Nat.cast_pos.mpr (h.cfg.1.image _).card_pos
  have hB : (0 : ℝ) < (P.image (blockGrid N b)).card :=
    Nat.cast_pos.mpr (h.cfg.1.image _).card_pos
  have he := conditional_bounds_of_uniform_atoms
    (fun _ : IΩ P T => unif P m) q (fun _ => (unif_pos h.cfg.1 hm).le) hq
    (sum_unif h.cfg.1 hm hT) hq1 hK (div_pos hA hB) hdom
    (cLab N b P T) (cLab N a P T) (fun ω _ => h.point_window_atom hab hb ω)
  rw [Real.log_div hA.ne' hB.ne'] at he
  constructor <;> linarith only [he.1, he.2]

end Submission.Obl.br3_ren_wang.Narrow
