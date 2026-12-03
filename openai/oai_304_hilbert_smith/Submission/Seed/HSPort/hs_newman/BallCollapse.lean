-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/BallCollapse.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.OpenCollapse
public import Submission.Seed.HSPort.hs_newman.CompactExtension

/-!
# Collapsing a ball in the target

The fixed unit-ball collapse is composed with translation and dilation. This
makes its dependence on the center, radius, and input jointly continuous.
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set Metric

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radially identify the unit ball with the whole space and collapse its
complement to infinity. -/
def unitBallCollapse : C(E, OnePoint E) :=
  openSetCollapse (ball (0 : E) 1) isOpen_ball Homeomorph.unitBall.symm

lemma unitBallCollapse_eq_zero_iff (x : E) :
    unitBallCollapse x = ((0 : E) : OnePoint E) ↔ x = 0 := by
  change openSetCollapse (ball (0 : E) 1) isOpen_ball Homeomorph.unitBall.symm x =
    ((0 : E) : OnePoint E) ↔ x = 0
  rw [openSetCollapse_fiber]
  simp only [Homeomorph.symm_symm, Homeomorph.coe_unitBall_apply_zero]

lemma unitBallCollapse_of_one_le_norm (x : E) (hx : 1 ≤ ‖x‖) :
    unitBallCollapse x = OnePoint.infty := by
  apply openSetCollapse_of_notMem
  simpa only [mem_ball, dist_zero_right, not_lt] using hx

/-- The ball collapse with a variable center and nonzero radius. -/
def ballCollapse (c : E) (r : ℝ) : C(E, OnePoint E) :=
  unitBallCollapse.comp ⟨fun x => r⁻¹ • (x - c), by fun_prop⟩

lemma ballCollapse_apply (c x : E) (r : ℝ) :
    ballCollapse c r x = unitBallCollapse (r⁻¹ • (x - c)) := by rfl

lemma ballCollapse_eq_zero_iff (c x : E) (r : ℝ) (hr : r ≠ 0) :
    ballCollapse c r x = ((0 : E) : OnePoint E) ↔ x = c := by
  rw [ballCollapse_apply, unitBallCollapse_eq_zero_iff]
  simp [hr, sub_eq_zero]

lemma ballCollapse_of_le_dist (c x : E) (r : ℝ) (hr : 0 < r)
    (hx : r ≤ dist x c) : ballCollapse c r x = OnePoint.infty := by
  rw [ballCollapse_apply]
  apply unitBallCollapse_of_one_le_norm
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, dist_eq_norm] at *
  exact (one_le_inv_mul₀ hr).mpr hx

/-- Joint continuity, including moving target points. -/
theorem continuous_ballCollapse {P : Type*} [TopologicalSpace P]
    {c : P → E} {r : P → ℝ} {f : P → E}
    (hc : Continuous c) (hr : Continuous r) (hf : Continuous f)
    (hne : ∀ p, r p ≠ 0) :
    Continuous (fun p => ballCollapse (c p) (r p) (f p)) := by
  simp only [ballCollapse_apply]
  exact unitBallCollapse.continuous.comp ((hr.inv₀ hne).smul (hf.sub hc))

section Compact

variable [FiniteDimensional ℝ E]

/-- The unit-ball collapse as a map of one-point compactifications. -/
def compactUnitBallCollapse : C(OnePoint E, OnePoint E) :=
  openSetCollapse (((↑) : E → OnePoint E) '' ball (0 : E) 1)
    (OnePoint.isOpen_image_coe.mpr isOpen_ball)
    ((OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (ball (0 : E) 1)).symm.trans
      Homeomorph.unitBall.symm)

lemma compactUnitBallCollapse_coe (x : E) :
    compactUnitBallCollapse (x : OnePoint E) = unitBallCollapse x := by
  let V : Set E := ball 0 1
  let i : V ≃ₜ ((↑) : E → OnePoint E) '' V :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage V
  by_cases hx : x ∈ V
  · have hx' : (x : OnePoint E) ∈ ((↑) : E → OnePoint E) '' V := ⟨x, hx, rfl⟩
    change openSetCollapse _ _ (i.symm.trans Homeomorph.unitBall.symm) (x : OnePoint E) =
      openSetCollapse V isOpen_ball Homeomorph.unitBall.symm x
    rw [openSetCollapse_apply _ _ _ ⟨(x : OnePoint E), hx'⟩,
      openSetCollapse_apply _ _ _ ⟨x, hx⟩]
    have hi : i.symm ⟨(x : OnePoint E), hx'⟩ = ⟨x, hx⟩ := i.symm_apply_apply ⟨x, hx⟩
    change ((Homeomorph.unitBall.symm (i.symm ⟨(x : OnePoint E), hx'⟩) : E) : OnePoint E) =
      ((Homeomorph.unitBall.symm ⟨x, hx⟩ : E) : OnePoint E)
    rw [hi]
  · have hx' : (x : OnePoint E) ∉ ((↑) : E → OnePoint E) '' V := by
      simpa only [OnePoint.coe_injective.mem_set_image] using hx
    change openSetCollapse _ _ (i.symm.trans Homeomorph.unitBall.symm) (x : OnePoint E) =
      openSetCollapse V isOpen_ball Homeomorph.unitBall.symm x
    rw [openSetCollapse_of_notMem _ _ _ _ hx', openSetCollapse_of_notMem _ _ _ _ hx]

lemma compactUnitBallCollapse_infty :
    compactUnitBallCollapse (OnePoint.infty : OnePoint E) = OnePoint.infty := by
  apply openSetCollapse_of_notMem
  rintro ⟨x, _, hx⟩
  exact OnePoint.coe_ne_infty x hx

/-- Translation and nonzero dilation, with the formula used by `ballCollapse`. -/
def ballNormalizingHomeomorph (c : E) (r : ℝ) (hr : r ≠ 0) : E ≃ₜ E where
  toFun x := r⁻¹ • (x - c)
  invFun x := r • x + c
  left_inv x := by simp [smul_smul, hr]
  right_inv x := by simp [smul_smul, hr]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A target-ball collapse defined on the whole compactification. -/
def compactBallCollapse (c : E) (r : ℝ) (hr : r ≠ 0) : C(OnePoint E, OnePoint E) :=
  compactUnitBallCollapse.comp ((ballNormalizingHomeomorph c r hr).onePointCongr : C(_, _))

lemma compactBallCollapse_coe (c x : E) (r : ℝ) (hr : r ≠ 0) :
    compactBallCollapse c r hr (x : OnePoint E) = ballCollapse c r x := by
  change compactUnitBallCollapse ((r⁻¹ • (x - c) : E) : OnePoint E) = _
  rw [compactUnitBallCollapse_coe, ballCollapse_apply]

lemma compactBallCollapse_infty (c : E) (r : ℝ) (hr : r ≠ 0) :
    compactBallCollapse c r hr OnePoint.infty = OnePoint.infty := by
  exact compactUnitBallCollapse_infty

lemma compactBallCollapse_zero_fiber (c : E) (r : ℝ) (hr : r ≠ 0) :
    compactBallCollapse c r hr ⁻¹' {((0 : E) : OnePoint E)} = {(c : OnePoint E)} := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [compactBallCollapse_infty]
  | coe x =>
    simp only [mem_preimage, mem_singleton_iff, compactBallCollapse_coe,
      ballCollapse_eq_zero_iff c x r hr, OnePoint.coe_eq_coe]

/-- A ball collapse has unit degree in every available rank-one homology
coordinate of dimension at least two. -/
theorem isUnit_homologicalDegree_compactBallCollapse
    (c : E) (r : ℝ) (hr : r ≠ 0) (k : ℕ)
    (e : HomologyCoordinate (OnePoint E) (k + 2)) :
    IsUnit (homologicalDegree e e (compactBallCollapse c r hr)) := by
  rw [compactBallCollapse, homologicalDegree_comp e e e]
  apply IsUnit.mul
  · exact isUnit_homologicalDegree_openSetCollapse _ _ _ k e e
  · exact isUnit_homologicalDegree_homeomorph e e _

end Compact

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- Collapse a small target ball and extend by infinity over the source.
The hypothesis is precisely a positive gap from the boundary image. -/
theorem exists_compactified_ball_map (W : Set X) (hWo : IsOpen W)
    (hK : IsCompact (closure W)) (f : C(closure W, E))
    (c : E) (r : ℝ) (hr : 0 < r)
    (hgap : ∀ x : closure W, (x : X) ∉ W → r ≤ dist (f x) c) :
    ∃ G : C(OnePoint X, OnePoint E),
      (∀ x : closure W, G ((x : X) : OnePoint X) = ballCollapse c r (f x)) ∧
      (∀ x : OnePoint X, x ∉ ((↑) : X → OnePoint X) '' W → G x = OnePoint.infty) := by
  apply exists_compactified_extension W hWo hK ((ballCollapse c r).comp f) OnePoint.infty
  intro x hx
  exact ballCollapse_of_le_dist c (f x) r hr (hgap x hx)

omit [T2Space X] [LocallyCompactSpace X] in
/-- The compactified map has exactly the original fiber over the ball center. -/
theorem compactified_ball_map_zero_fiber (W : Set X) (f : C(closure W, E))
    (c : E) (r : ℝ) (hr : r ≠ 0) (G : C(OnePoint X, OnePoint E))
    (hG : ∀ x : closure W, G ((x : X) : OnePoint X) = ballCollapse c r (f x))
    (hout : ∀ x : OnePoint X, x ∉ ((↑) : X → OnePoint X) '' W → G x = OnePoint.infty) :
    G ⁻¹' {((0 : E) : OnePoint E)} = ((↑) : X → OnePoint X) ''
      {x | ∃ hx : x ∈ closure W, x ∈ W ∧ f ⟨x, hx⟩ = c} := by
  rw [compactified_extension_fiber W ((ballCollapse c r).comp f) G OnePoint.infty
    ((0 : E) : OnePoint E) (OnePoint.infty_ne_coe _) hG hout]
  congr 1
  ext x
  simp only [mem_ofPred_eq, ContinuousMap.comp_apply, ballCollapse_eq_zero_iff c _ r hr]

/-- Joint compactification for maps, target points, and radii varying in a
parameter space, with a common compact support in the source. -/
theorem exists_parametric_compactified_ball_map {P : Type*} [TopologicalSpace P]
    (W : Set X) (hWo : IsOpen W) (hK : IsCompact (closure W))
    (f : C(P × closure W, E)) (c : C(P, E)) (r : C(P, ℝ))
    (hr : ∀ p, 0 < r p)
    (hgap : ∀ p (x : closure W), (x : X) ∉ W → r p ≤ dist (f (p, x)) (c p)) :
    ∃ G : C(P × OnePoint X, OnePoint E),
      (∀ p (x : closure W),
        G (p, ((x : X) : OnePoint X)) = ballCollapse (c p) (r p) (f (p, x))) ∧
      (∀ p (x : OnePoint X), x ∉ ((↑) : X → OnePoint X) '' W →
        G (p, x) = OnePoint.infty) := by
  let F : C(P × closure W, OnePoint E) := ⟨
    fun z => ballCollapse (c z.1) (r z.1) (f z),
    continuous_ballCollapse (c.continuous.comp continuous_fst)
      (r.continuous.comp continuous_fst) f.continuous (fun z => (hr z.1).ne')⟩
  apply exists_parametric_compactified_extension W hWo hK F OnePoint.infty
  intro p x hx
  exact ballCollapse_of_le_dist (c p) (f (p, x)) (r p) (hr p) (hgap p x hx)

end

end Submission.Seed.HSPort.hs_newman
