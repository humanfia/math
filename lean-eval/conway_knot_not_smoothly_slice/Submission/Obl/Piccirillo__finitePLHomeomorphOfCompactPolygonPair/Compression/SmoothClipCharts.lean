-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SmoothClipCharts.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.StraightenLiftedMass
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.ClippedPolyhedra

/-! The global defining function of the clipped region is regular in every
physical projection chart, including simultaneous regularity at the corner. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (LiftedCells PolyhedralSheet)
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open scoped ContDiff

def cornerRegion {Y : Type*} (p : Y → R3) (ρ : R3 → ℝ) (σ : ℝ) (ψ : Y → ℝ) :=
  {y | ψ y ≤ 0 ∧ σ*ρ (p y) ≤ 0}

def cornerRim {Y : Type*} (p : Y → R3) (ρ : R3 → ℝ) (σ : ℝ) (ψ : Y → ℝ) :=
  {y | y ∈ cornerRegion p ρ σ ψ ∧ (ψ y = 0 ∨ ρ (p y) = 0)}

structure RegularCutoff {Y : Type*} [TopologicalSpace Y] (p : Y → R3) (ρ : R3 → ℝ) where
  height : C(Y,ℝ)
  smooth : ∀ e : OpenPartialHomeomorph Y R3, (∀ y, e y = p y) → ContDiffOn ℝ ∞ (height ∘ e.symm) e.target
  regular : ∀ e : OpenPartialHomeomorph Y R3, (∀ y, e y = p y) → ∀ x ∈ e.target, height (e.symm x) = 0 →
    fderiv ℝ (height ∘ e.symm) x ≠ 0 ∧ (ρ x = 0 → ∀ c : ℝ, fderiv ℝ (height ∘ e.symm) x ≠ c • fderiv ℝ ρ x)

private theorem read_on_sheet {Y : Type*} [TopologicalSpace Y] {p : Y → R3}
    (e : OpenPartialHomeomorph Y R3) (read : ∀ y, e y = p y) {x : R3} (hx : x ∈ e.target)
    {g : Y → ℝ} {H : R3 → ℝ} (rep : g =ᶠ[𝓝 (e.symm x)] H ∘ p) :
    g ∘ e.symm =ᶠ[𝓝 x] H := by
  filter_upwards [(e.continuousAt_symm hx).tendsto.eventually rep,e.open_target.mem_nhds hx] with z h hz
  exact h.trans (congrArg H ((read _).symm.trans (e.right_inv hz)))

namespace MarkedPatchData
variable {Y ι : Type} [TopologicalSpace Y] [T2Space Y] {q : Y → R3} {T : SimplicialComplex ℝ R3}
    {F : LiftedCells q T ι} [Fintype ι] [Fintype F.vertices] [DecidableEq F.vertices]
    {S U : Set Y} {level side : Set R3} (D : MarkedPatchData F S U level side)
    {χ : R3 ≃ₜ R3} (C : SimplexCoordinates T χ)

include C in
theorem regular_cutoff (hq : IsLocalHomeomorph q) (ρ : R3 → ℝ) (dρ : Differentiable ℝ ρ) (σ : ℝ)
    (lev : ∀ x, x ∈ level ↔ ρ (χ x) = 0) (sgn : ∀ x, x ∈ side ↔ σ*ρ (χ x) ≤ 0) :
    ∃ Ψ : RegularCutoff (χ ∘ q) ρ, ∃ g : Y ≃ₜ Y,
      (∀ x ∈ S, Ψ.height x < 0) ∧ cornerRegion (χ ∘ q) ρ σ Ψ.height ⊆ U ∧
      g '' D.clipped = cornerRegion (χ ∘ q) ρ σ Ψ.height ∧ g '' D.clippedRim = cornerRim (χ ∘ q) ρ σ Ψ.height := by
  obtain ⟨b,sm,low,high,lower⟩ := D.smooth_global_mass C hq
  let ψ : C(Y,ℝ) := .const _ (1/2:ℝ) - b
  have smooth (e : OpenPartialHomeomorph Y R3) (reads : ∀ y, e y = (χ ∘ q) y) :
      ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target := by
    intro x hx
    obtain ⟨H,sH,rep⟩ := sm (e.symm x)
    have h := read_on_sheet e reads hx rep
    have form : ψ ∘ e.symm =ᶠ[𝓝 x] (fun z => 1/2 - H z) := h.mono (fun z eq => congrArg (fun a : ℝ => 1/2-a) eq)
    exact ((contDiffAt_const.sub sH.contDiffAt).congr_of_eventuallyEq form).contDiffWithinAt
  have transv (e : OpenPartialHomeomorph Y R3) (reads : ∀ y, e y = (χ ∘ q) y) (x : R3) (hx : x ∈ e.target)
      (zero : ψ (e.symm x) = 0) : fderiv ℝ (ψ ∘ e.symm) x ≠ 0 ∧
        (ρ x = 0 → ∀ c : ℝ, fderiv ℝ (ψ ∘ e.symm) x ≠ c • fderiv ℝ ρ x) := by
    let y := e.symm x
    have byhalf : b y = 1/2 := (sub_eq_zero.mp zero).symm
    have bounds : D.height y ∈ Icc (1/4:ℝ) (3/4) := by
      constructor
      · by_contra! small
        exact (low y small.le).ne byhalf
      · by_contra! large
        exact (high y large.le).ne byhalf.symm
    have yf := belongs_of_positive D.realization D.marked (show 0 < D.height y by linarith [bounds.1])
    let w := D.realization.symm ⟨y,yf⟩
    have yw : (D.realization w).val = y := congrArg Subtype.val (D.realization.apply_symm_apply _)
    have massEq := (D.height_at w).symm.trans (congrArg D.height yw)
    have bw : mass D.marked w.val ∈ Icc (1/4:ℝ) (3/4) := massEq.symm ▸ bounds
    have proj : χ (q (D.realization w).val) = x := (congrArg (χ ∘ q) yw).trans ((reads y).symm.trans (e.right_inv hx))
    obtain ⟨H,_,rep,slope⟩ := lower w bw
    rw [yw] at rep
    rw [proj] at slope
    let v := RealizedRadial.velocity F C D.marked w
    have form : ψ ∘ e.symm =ᶠ[𝓝 x] (fun z => 1/2-H z) := (read_on_sheet e reads hx rep).mono
      (fun z eq => congrArg (fun a : ℝ => 1/2-a) eq)
    have deriv : fderiv ℝ (ψ ∘ e.symm) x = -fderiv ℝ H x := form.fderiv_eq.trans (fderiv_const_sub _)
    constructor
    · intro vanishes
      have atv := congrArg (fun L : R3 →L[ℝ] ℝ => L v) (deriv.symm.trans vanishes)
      change -(fderiv ℝ H x v) = 0 at atv
      change 1/8 ≤ fderiv ℝ H x v at slope
      linarith
    · intro atLevel c multiple
      have physical : χ (RealizedRadial.position F w.val) = x := (congrArg χ (D.projects w).symm).trans proj
      obtain ⟨i,wi,flat⟩ := D.carries level (by simp) w ((lev _).mpr (physical ▸ atLevel))
      have tangent := RealizedRadial.chord_tangent F C D.marked w i wi
        (show 0 < mass D.marked w.val by linarith [bw.1]) ρ (dρ _) (fun y hy => (lev y).mp (flat hy))
      rw [physical] at tangent
      have atv := congrArg (fun L : R3 →L[ℝ] ℝ => L v) (deriv.symm.trans multiple)
      change -(fderiv ℝ H x v) = c * fderiv ℝ ρ x v at atv
      change fderiv ℝ ρ x v = 0 at tangent
      change 1/8 ≤ fderiv ℝ H x v at slope
      rw [tangent,mul_zero] at atv
      linarith
  let Ψ : RegularCutoff (χ ∘ q) ρ := ⟨ψ,smooth,transv⟩
  have monotone (z : D.midWeights) : StrictMonoOn (fun t => b (D.intervalPoint z t)) (Icc (1/4:ℝ) (3/4)) := by
    apply RealizedRadial.strictMono_ray F C D.marked D.realization D.projects b.continuous.continuousOn _ (D.midBody z) (D.mid_mix z)
    intro w hw
    obtain ⟨H,cH,rep,dH⟩ := lower w hw
    exact ⟨H,cH.differentiable (by simp) _,rep,(by norm_num : (0:ℝ)<1/8).trans_le dH⟩
  obtain ⟨g,_,points⟩ := D.straighten_mass b low high monotone
  have member (x : Y) : x ∈ D.clipped ↔ g x ∈ cornerRegion (χ ∘ q) ρ σ ψ :=
    and_congr ((points x).1.trans sub_nonpos.symm) (((points x).2.2 side (by simp)).trans (sgn _))
  have boundary (x : Y) : x ∈ D.clippedRim ↔ g x ∈ cornerRim (χ ∘ q) ρ σ ψ := by
    apply and_congr (member x)
    exact or_congr ((points x).2.1.trans (eq_comm.trans sub_eq_zero.symm))
      (((points x).2.2 level (by simp)).trans (lev _))
  refine ⟨Ψ,g,fun x hx => sub_neg.mpr (high x (by rw [D.height_on_mark hx]; norm_num)),?_,?_,?_⟩
  · intro y hy
    apply D.within (belongs_of_positive D.realization D.marked _)
    by_contra! small
    exact (low y (small.trans (by norm_num))).not_ge (sub_nonpos.mp hy.1)
  · ext y
    obtain ⟨x,rfl⟩ := g.surjective y
    rw [g.injective.mem_set_image]
    exact member x
  · ext y
    obtain ⟨x,rfl⟩ := g.surjective y
    rw [g.injective.mem_set_image]
    exact boundary x

end MarkedPatchData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
