-- Adapted from o003/x0008, a23e34a, Submission/Obl/Disk__nontrivialFundamentalGroup/CollisionPullback.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.Sectors
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.Infinity

/-!
# The six-edge form in collision coordinates

Each factored chord supplies a radius and a unit direction extending through
every corner of a closed sector. On its positive locus the extended forms
are the pullbacks of the propagator at the original configuration.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open NormedSpace Filter Topology
open scoped ContDiff

noncomputable section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem pull_comp_at {f : X → Y} {g : Y → Z} (η : ThreeForm Z) {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pull f (pull g η) x = pull (g ∘ f) η x := by
  unfold pull
  rw [fderiv_comp x hg hf]
  rfl

theorem pull_congr_nhds {f g : X → Y} (η : ThreeForm Y) {x : X} (h : f =ᶠ[𝓝 x] g) :
    pull f η x = pull g η x := by
  simp only [pull, h.self_of_nhds, h.fderiv_eq]

def pairToPolar (z : PairChart) : PolarChart :=
  let d := z.2.2 - z.2.1
  (z.1, z.2.1, ‖d‖, normalize d)

theorem smooth_pairToPolar {z : PairChart} (h : z.2.2 - z.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ pairToPolar z := by
  let d (w : PairChart) := w.2.2 - w.2.1
  have hd : ContDiffAt ℝ ∞ d z := by dsimp [d]; fun_prop
  have hn := (contDiffAt_norm ℝ h).comp z hd
  have hu : ContDiffAt ℝ ∞ (fun w ↦ normalize (d w)) z :=
    (hn.inv (norm_ne_zero_iff.mpr h)).smul hd
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk (hn.prodMk hu))

def factoredPolar (b : X → Base) (y : X → E) (s : X → ℝ) (v : X → E) (x : X) :
    PolarChart := (b x, y x, s x * ‖v x‖, normalize (v x))

theorem smooth_factoredPolar {b : X → Base} {y : X → E} {s : X → ℝ} {v : X → E} {x : X}
    (hb : ContDiffAt ℝ ∞ b x) (hy : ContDiffAt ℝ ∞ y x) (hs : ContDiffAt ℝ ∞ s x)
    (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0) : ContDiffAt ℝ ∞ (factoredPolar b y s v) x := by
  have hnorm := (contDiffAt_norm ℝ hn).comp x hv
  have hu : ContDiffAt ℝ ∞ (fun z ↦ normalize (v z)) x :=
    (hnorm.inv (norm_ne_zero_iff.mpr hn)).smul hv
  exact hb.prodMk (hy.prodMk ((hs.mul hnorm).prodMk hu))

/-- Pull back the polar propagator along a factored chord whose vector
stays nonzero, allowing the scalar factor to reach zero. -/
theorem smoothAt_factored_edge {p : SmoothLoop} (w : Propagator p)
    {b : X → Base} {y : X → E} {s : X → ℝ} {v : X → E} {x : X}
    (hb : ContDiffAt ℝ ∞ b x) (hy : ContDiffAt ℝ ∞ y x) (hs : ContDiffAt ℝ ∞ s x)
    (hv : ContDiffAt ℝ ∞ v x) (hx : b x ∈ square) (hpos : 0 ≤ s x) (hn : v x ≠ 0) :
    ContDiffAt ℝ ∞ (pull (factoredPolar b y s v) w.form) x :=
  smoothAt_pull (smooth_factoredPolar hb hy hs hv hn)
    (w.smooth _ hx (mul_nonneg hpos (norm_nonneg _)) (norm_normalize_eq_one_iff.mpr hn))

private theorem pull_factoredPolar_eq {b : X → Base} {y z : X → E} {s : X → ℝ} {v : X → E}
    (η : ThreeForm PolarChart) {x : X} (hb : DifferentiableAt ℝ b x) (hy : DifferentiableAt ℝ y x)
    (hz : DifferentiableAt ℝ z x) (hs : ContinuousAt s x) (hpos : 0 < s x) (hn : v x ≠ 0)
    (hfactor : ∀ a, z a - y a = s a • v a) :
    pull (fun a ↦ (b a,y a,z a)) (interior η) x = pull (factoredPolar b y s v) η x := by
  let f (a : X) : PairChart := (b a,y a,z a)
  change pull f (pull pairToPolar η) x = _
  have hne : (f x).2.2 - (f x).2.1 ≠ 0 := by
    change z x - y x ≠ 0
    rw [hfactor]
    exact smul_ne_zero hpos.ne' hn
  rw [pull_comp_at η (hb.prodMk (hy.prodMk hz)) ((smooth_pairToPolar hne).differentiableAt (by simp))]
  apply pull_congr_nhds
  filter_upwards [hs.eventually_const_lt hpos] with a ha
  simp [Function.comp_apply, pairToPolar, factoredPolar, hfactor a, norm_smul,
    Real.norm_eq_abs, abs_of_pos ha, normalize_smul_of_pos ha]

/-- One edge, in either label order, extends smoothly to the closed
coordinate sector with its actual interior value against the propagator. -/
theorem exists_collision_edge {p : SmoothLoop} (w : Propagator p) (t : ℝ)
    (ρ : Equiv.Perm (Fin 3)) {a : X → Base} {b : X → E} {r : X → Fin 3 → ℝ}
    {q : X → Fin 3 → Fin 3 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hr : ∀ l, ContDiff ℝ ∞ (fun x ↦ r x l)) (hq : ∀ l j, ContDiff ℝ ∞ (fun x ↦ q x l j))
    {i j : Fin 4} (hij : i ≠ j) :
    ∃ η : ThreeForm X,
      (∀ x, a x ∈ square → (∀ l, 0 ≤ r x l) → ContDiffAt ℝ ∞ η x) ∧
      ∀ x, (∀ l, 0 < r x l) → η x =
        pull (fun y ↦ (a y,sectorPosition t ρ (b y) (r y) (q y) i,
          sectorPosition t ρ (b y) (r y) (q y) j)) (interior w.form) x := by
  let f (i : Fin 4) (x : X) := sectorPosition t ρ (b x) (r x) (q x) i
  have hpos (i) : ContDiff ℝ ∞ (f i) := contDiff_sectorPosition t ρ hb hr hq i
  obtain ⟨m,v,hv,hn,hfactor⟩ := exists_smooth_sector_chord t ρ b hr hq hij
  let s (x : X) := sectorScale ρ (r x) m
  have hs : ContDiff ℝ ∞ s := contDiff_sectorScale ρ hr m
  refine ⟨pull (factoredPolar a (f i) s v) w.form, ?_, ?_⟩
  · intro x hbase hx
    exact smoothAt_factored_edge w ha.contDiffAt (hpos _).contDiffAt hs.contDiffAt
      hv.contDiffAt hbase (sectorScale_nonneg ρ hx _) (hn x hx)
  · intro x hx
    exact (pull_factoredPolar_eq w.form (ha.differentiable (by simp) x)
      ((hpos i).differentiable (by simp) x) ((hpos j).differentiable (by simp) x) hs.continuous.continuousAt
      (sectorScale_pos ρ hx _) (hn x (fun l ↦ (hx l).le)) (v := v) hfactor).symm

theorem smoothAt_edge_product {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (forms : Fin k → ThreeForm P) {x : P} (hs : ∀ e, ContDiffAt ℝ ∞ (forms e) x) :
    ContDiffAt ℝ ∞ (fun y ↦ edgeWedge (fun e ↦ forms e y)) x :=
  (contDiff_edgeWedge (r := ∞)).contDiffAt.comp x (contDiffAt_pi.mpr hs)

/-- Simultaneous smooth extension of the whole edge product. The parameter
space may have more than eighteen dimensions, as in a homotopy. -/
theorem exists_collision_form {p : SmoothLoop} (w : Propagator p) (t : ℝ)
    (ρ : Equiv.Perm (Fin 3)) {a : X → Base} {b : X → E} {r : X → Fin 3 → ℝ}
    {q : X → Fin 3 → Fin 3 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hr : ∀ l, ContDiff ℝ ∞ (fun x ↦ r x l)) (hq : ∀ l j, ContDiff ℝ ∞ (fun x ↦ q x l j))
    {k : ℕ} (i j : Fin k → Fin 4) (hij : ∀ e, i e ≠ j e) :
    ∃ η : X → X [⋀^(Fin k × Fin 3)]→L[ℝ] ℝ,
      (∀ x, a x ∈ square → (∀ l, 0 ≤ r x l) → ContDiffAt ℝ ∞ η x) ∧
      ∀ x, (∀ l, 0 < r x l) → η x =
        edgeWedge (fun e ↦ pull (fun y ↦ (a y,sectorPosition t ρ (b y) (r y) (q y) (i e),
          sectorPosition t ρ (b y) (r y) (q y) (j e))) (interior w.form) x) := by
  choose forms hs he using (fun e ↦ exists_collision_edge w t ρ ha hb hr hq (hij e))
  refine ⟨fun x ↦ edgeWedge (fun e ↦ forms e x), ?_, ?_⟩
  · intro x hbase hx
    exact (contDiff_edgeWedge (r := ∞)).contDiffAt.comp x
      (contDiffAt_pi.mpr fun e ↦ hs e x hbase hx)
  · intro x hx
    simp_rw [he _ x hx]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
