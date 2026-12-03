-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/PencilEntropy.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/PencilEntropy.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Model
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence

/-!
Exact coarse pencil entropy in the accepted o207 incidence law. General
fiber counting and the finite entropy formula are imported. The common
prefix population is kept until its logarithm cancels from the answer.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open Submission.Obl.br3_rw_regularize (blockGrid)

-- Product-instance workaround also used by this LOT tree's o157/x0782,
-- TubeChain.lean (a4e524d1); the instances are local to this namespace/file.
local instance incPairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

local instance incTripleMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass ((IΩ P T × IΩ P T) × IΩ P T) :=
  Prod.instMeasurableSingletonClass

noncomputable def pencilLabel {K : Type*} (tag : Plane → K)
    (P : Finset Plane) (T : Plane → Finset Plane) [Nonempty (IΩ P T)] :
    IΩ P T → IΩ P T := lab (fun ω : IΩ P T => tag ω.1.2)

private theorem card_point_tag {K : Type*} [DecidableEq K]
    (P : Finset Plane) (T : Plane → Finset Plane) (tag : Plane → K)
    (x l : Plane) (hx : x ∈ P) :
    ((incPairs P T).filter (fun q => (tag q.2, q.1) = (tag l, x))).card =
      ((T x).filter (fun v => tag v = tag l)).card := by
  classical
  rw [card_filter_incPairs, sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · exact fun h => (h hx).elim

/-- Original pins have their exact uniform marginal under `incLaw`. -/
theorem point_fiber_mass {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    [Nonempty (IΩ P T)] (hT : ∀ x ∈ P, (T x).card = m) (ω : IΩ P T) :
    fiberMass (fun _ => unif P m) (pointLab P T) (pointLab P T ω) =
      (m : ℝ) * unif P m := by
  have hω := mem_incPairs.mp ω.2
  rw [fiberMass_uniform (fun q => ((), q.1)) (pointLab P T)
    (by intro u v; simp [pointLab, lab_eq_iff]) ω,
    card_point_tag P T (fun _ => ()) ω.1.1 ω.1.2 hω.1]
  simp [hT _ hω.1]

/-- Keeping the point label, a tagged line atom has exactly the original
tag population times the uniform incidence weight. -/
theorem pencil_point_fiber_mass {K : Type*} [DecidableEq K]
    {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    [Nonempty (IΩ P T)] (tag : Plane → K) (ω : IΩ P T) :
    fiberMass (fun _ => unif P m)
      (fun v => (pencilLabel tag P T v, pointLab P T v))
      (pencilLabel tag P T ω, pointLab P T ω) =
        (((T ω.1.1).filter (fun l => tag l = tag ω.1.2)).card : ℝ) * unif P m := by
  have hω := mem_incPairs.mp ω.2
  rw [fiberMass_uniform (fun q => (tag q.2, q.1))
    (fun v => (pencilLabel tag P T v, pointLab P T v))
    (by intro u v; simp [pencilLabel, pointLab, lab_eq_iff]) ω,
    card_point_tag P T tag ω.1.1 ω.1.2 hω.1]

/-- Common tag populations give the exact coarse conditional entropy.
The tag alphabet may be infinite; canonical labels remain finite. -/
theorem conditional_pencilLabel_of_population {K : Type*} [DecidableEq K]
    {P : Finset Plane} {T : Plane → Finset Plane} {m r : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m) (hr : 0 < r)
    (hT : ∀ x ∈ P, (T x).card = m) (tag : Plane → K)
    (hpop : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun v => tag v = tag l)).card = r) :
    conditional (incLaw P T m) (pencilLabel tag P T) (pointLab P T) =
      Real.log (m : ℝ) - Real.log (r : ℝ) := by
  classical
  unfold incLaw
  rw [conditional_table_eq_sum _ (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hT)]
  have htag : ∀ ω : IΩ P T,
      fiberMass (fun _ => unif P m)
        (fun v => (pencilLabel tag P T v, pointLab P T v))
        (pencilLabel tag P T ω, pointLab P T ω) = (r : ℝ) * unif P m := by
    intro ω
    rw [pencil_point_fiber_mass]
    have hω := mem_incPairs.mp ω.2
    rw [hpop ω.1.1 hω.1 ω.1.2 hω.2]
  simp_rw [point_fiber_mass hT, htag]
  rw [Real.log_mul (Nat.cast_pos.mpr hm).ne' (unif_pos hP hm).ne',
    Real.log_mul (Nat.cast_pos.mpr hr).ne' (unif_pos hP hm).ne']
  simp_rw [show Real.log (m : ℝ) + Real.log (unif P m) -
      (Real.log (r : ℝ) + Real.log (unif P m)) =
      Real.log (m : ℝ) - Real.log (r : ℝ) by ring]
  rw [← sum_mul, sum_unif hP hm hT, one_mul]

/-- The frozen exact regularity makes every original coarse pencil
entropy the logarithm of its actual occupied count, including root cells. -/
theorem Source.pencil_entropy {ρ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    {k : ℕ} (hk : k ≤ n) {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    conditional (incLaw P T m) (pencilLabel (blockGrid N k) P T) (pointLab P T) =
      Real.log (((T x₀).image (blockGrid N k)).card : ℝ) := by
  have hm := h.cfg.2.2.2.2.1
  have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  have hL : (T x₀).Nonempty := card_pos.mp (by rw [hcard x₀ hx₀]; exact hm)
  obtain ⟨l₀, hl₀⟩ := hL
  have hL : (T x₀).Nonempty := ⟨l₀, hl₀⟩
  let r := ((T x₀).filter (fun v => blockGrid N k v = blockGrid N k l₀)).card
  have hr : 0 < r := card_pos.mpr ⟨l₀, mem_filter.mpr ⟨hl₀, rfl⟩⟩
  have hpop : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun v => blockGrid N k v = blockGrid N k l)).card = r :=
    fun x hx l hl => h.pencil_regular k hk x hx x₀ hx₀ l hl l₀ hl₀
  have he := conditional_pencilLabel_of_population h.cfg.1 hm hr hcard (blockGrid N k) hpop
  have hprod := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
    (T x₀) (blockGrid N k) l₀ hl₀ (fun l hl => hpop x₀ hx₀ l hl)
  have hprod' : (m : ℝ) =
      (((T x₀).image (blockGrid N k)).card : ℝ) * r := by
    exact_mod_cast (hcard x₀ hx₀).symm.trans hprod
  rw [he, hprod', Real.log_mul
    (Nat.cast_pos.mpr (hL.image _).card_pos).ne' (Nat.cast_pos.mpr hr).ne']
  ring

/-- The remaining conditional pencil entropy is exact, including the
case in which it vanishes. No positive fine pencil dimension is assumed. -/
theorem Source.fine_pencil_entropy {ρ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    {k : ℕ} (hk : k ≤ n) {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    conditional (incLaw P T m) (lineLab P T)
      (fun ω => (pencilLabel (blockGrid N k) P T ω, pointLab P T ω)) =
        Real.log (m : ℝ) - Real.log (((T x₀).image (blockGrid N k)).card : ℝ) := by
  have hm := h.cfg.2.2.2.2.1
  have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  letI := incLaw_prob h.cfg.1 hm hcard
  let C := pencilLabel (blockGrid N k) P T
  let X := pointLab P T
  let L := lineLab P T
  have hC (ω : IΩ P T) : C ω = C (L ω) := by
    dsimp only [C, L, pencilLabel]
    rw [lab_eq_iff]
    exact congrArg (blockGrid N k) (lab_key (fun ω : IΩ P T => ω.1.2) ω).symm
  have hpair : conditional (incLaw P T m) (fun ω => (L ω, C ω)) X =
      conditional (incLaw P T m) L X := by
    unfold conditional
    congr 1
    exact entropy_eq_of_maps (incLaw P T m) Measurable.of_discrete Measurable.of_discrete
      (fun p => (p.1.1, p.2)) (fun p => ((p.1, C p.1), p.2))
      (fun _ => rfl) (fun ω => by simp [hC ω])
  have hchain := conditional_chain (incLaw P T m)
    (X := L) (Y := C) (Z := X)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [hpair] at hchain
  have hL := conditional_line_point h.cfg.1 hm hcard
  have hprefix := h.pencil_entropy hk hx₀
  change conditional (incLaw P T m) L (fun ω => (C ω, X ω)) = _
  dsimp only [L, X, C] at hchain
  linarith only [hchain, hL, hprefix]

end Submission.Obl.br3_ren_wang.Narrow
