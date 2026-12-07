-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/StaticTunnelRay.lean.
-- Adapted from: here:o050
-- Square and axial coordinates adapted from o005/x0066, TypeIWinding.lean.
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.TypeIPush

import Submission.Obl.Surgery__stationaryMeridianMoment.Area.TunnelAxes

/-! # The boundary path of the inverse stationary surgery on an axial ray -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.TypeIPush

open Set Metric
open Submission.Lib.MeridianLinks.PlaneMeridians
open scoped unitInterval ContDiff

noncomputable section

private abbrev cls {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x) :=
  FundamentalGroup.fromPath (.mk p)

/-- In a square with its left side constant the top path represents
the bottom path followed by the right path. -/
private theorem square_class {Y : Type*} [TopologicalSpace Y] {y : Y}
    (p q e : Path y y) (S : I × I → Y) (hS : Continuous S)
    (h₀ : ∀ t, S (0,t) = p t) (h₁ : ∀ t, S (1,t) = q t)
    (hl : ∀ s, S (s,0) = y) (hr : ∀ s, S (s,1) = e s) : cls q = cls e * cls p := by
  let H : p.toContinuousMap.Homotopy q.toContinuousMap :=
    { toFun := S, continuous_toFun := hS, map_zero_left := h₀, map_one_left := h₁ }
  have h := (Path.Homotopic.map_trans_evalAt H Path.id).pathCast p.source.symm q.target.symm
  rw [Path.cast_trans _ _ _ p.target.symm _, Path.cast_trans _ _ _ q.source.symm _] at h
  have hbottom : (Path.id.map p.continuous).cast p.source.symm p.target.symm = p := by ext; rfl
  have htop : (Path.id.map q.continuous).cast q.source.symm q.target.symm = q := by ext; rfl
  have hleft : (H.evalAt 0).cast p.source.symm q.source.symm = Path.refl y := by
    ext s; exact hl s
  have hright : (H.evalAt 1).cast p.target.symm q.target.symm = e := by ext s; exact hr s
  change ((Path.id.map p.continuous).cast _ _ |>.trans ((H.evalAt 1).cast _ _)).Homotopic
    (((H.evalAt 0).cast _ _).trans ((Path.id.map q.continuous).cast _ _)) at h
  rw [hbottom, htop, hleft, hright] at h
  have he := Path.Homotopic.Quotient.eq.mpr h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at he
  exact congrArg FundamentalGroup.fromPath he.symm

namespace Model

variable (M : Model)

def restrictPush : M.region ≃ₜ M.region :=
  M.push.toHomeomorph.subtype fun x ↦ ⟨fun hx ↦ M.mapsTo_push hx, fun hx ↦ by
    simpa using M.mapsTo_push_inv hx⟩

def axis (s : ℝ) : V := WithLp.toLp 2 (0,s)

theorem norm_axis (s : ℝ) : ‖axis s‖ = |s| := WithLp.norm_toLp_snd 2 ℂ ℝ s

theorem axis_mem {s : ℝ} (hlo : M.r/2 ≤ s) (hhi : s ≤ M.R) : axis s ∈ M.region := by
  have hs : 0 ≤ s := (half_pos M.positive).le.trans hlo
  change ‖axis s‖ ≤ M.R ∧ M.r ≤ ‖(0 : ℂ)-1‖ ∧ M.r ≤ ‖(0 : ℂ)-(-1)‖ ∧ M.r/2 ≤ ‖axis s‖
  simp only [norm_axis, abs_of_nonneg hs, zero_sub, norm_neg, norm_one, neg_neg]
  exact ⟨hhi, by linarith [M.small], by linarith [M.small], hlo⟩

def outerPoint : M.region := ⟨axis M.R, M.axis_mem (by linarith [M.room, M.positive]) le_rfl⟩

def innerPoint : M.region := ⟨axis (M.r/2), M.axis_mem le_rfl (by linarith [M.room, M.positive])⟩

/-- An arc from the outer wall to the marked ball. Its projection to the
twice-punctured plane is the constant path. -/
def ray : Path M.outerPoint M.innerPoint where
  toFun s := ⟨axis ((1-(s:ℝ))*M.R + (s:ℝ)*(M.r/2)), M.axis_mem
    (by nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) (show 0 ≤ M.R-M.r/2 by linarith [M.room, M.positive])])
    (by nlinarith [mul_nonneg s.2.1 (show 0 ≤ M.R-M.r/2 by linarith [M.room, M.positive])])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (WithLp.prod_continuous_toLp 2 ℂ ℝ).comp
    exact continuous_const.prodMk (by fun_prop)
  source' := by apply Subtype.ext; simp [outerPoint]
  target' := by apply Subtype.ext; simp [innerPoint]

theorem regular_of_mem {x : V} (hx : x ∈ M.region) : x.fst ∈ regular := by
  constructor
  · intro h
    have h' := hx.2.1
    rw [h, sub_self, norm_zero] at h'
    exact M.positive.not_ge h'
  · intro h
    have h' := hx.2.2.1
    rw [h, sub_self, norm_zero] at h'
    exact M.positive.not_ge h'

def project : C(M.region, Base) :=
  ⟨fun x ↦ ⟨x.val.fst, M.regular_of_mem x.property⟩,
    ((WithLp.continuous_fst 2 ℂ ℝ).comp continuous_subtype_val).subtype_mk _⟩

theorem moving_regular (t : I) (x : M.region) : (M.move t x.val).fst ∈ regular := by
  have avoid (a : ℂ) (ha : a = 1 ∨ a = -1) (hx : x.val.fst ≠ a) :
      (M.move t x.val).fst ≠ a := by
    intro h
    have fixed := M.tunnels t (M.move t x.val) a ha (by rw [h, sub_self, norm_zero]; linarith [M.positive])
    have eq := (M.move t).injective fixed
    exact hx (eq ▸ h)
  exact ⟨avoid 1 (Or.inl rfl) (M.regular_of_mem x.property).1,
    avoid (-1) (Or.inr rfl) (M.regular_of_mem x.property).2⟩

/-- Project through the isotopy, allowing its marked ball to move while
keeping the two tunnel cores fixed. -/
def movingProject : C(I × M.region, Base) :=
  ⟨fun u ↦ ⟨(M.move u.1 u.2.val).fst, M.moving_regular _ _⟩,
    ((WithLp.continuous_fst 2 ℂ ℝ).comp (M.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩

@[simp] theorem movingProject_zero (x : M.region) : M.movingProject (0,x) = M.project x := by
  apply Subtype.ext
  change (M.move 0 x.val).fst = x.val.fst
  rw [M.start]; rfl

@[simp] theorem movingProject_one (x : M.region) : M.movingProject (1,x) = M.project (M.restrictPush x) := rfl

@[simp] theorem movingProject_outer (t : I) : M.movingProject (t,M.outerPoint) = origin := by
  apply Subtype.ext
  change (M.move t (axis M.R)).fst = 0
  rw [M.exterior t _ (by rw [norm_axis, abs_of_nonneg (by linarith [M.room,M.positive])]; linarith [M.positive])]
  rfl

@[simp] theorem movingProject_inner (t : I) : M.movingProject (t,M.innerPoint) = word t := by
  apply Subtype.ext
  change (M.move t (axis (M.r/2))).fst = _
  rw [M.translate t _ (by rw [norm_axis, abs_of_pos (half_pos M.positive)]; linarith [M.positive])]
  change (word t).val + 0 = _
  exact add_zero _

@[simp] theorem inv_outer : M.restrictPush.symm M.outerPoint = M.outerPoint := by
  apply M.restrictPush.symm_apply_eq.mpr
  apply Subtype.ext
  exact (M.exterior 1 _ (by
    change M.R - M.r ≤ ‖axis M.R‖
    rw [norm_axis,abs_of_nonneg (by linarith [M.room,M.positive])]
    linarith [M.positive])).symm

@[simp] theorem inv_inner : M.restrictPush.symm M.innerPoint = M.innerPoint := by
  apply M.restrictPush.symm_apply_eq.mpr
  apply Subtype.ext
  change axis (M.r/2) = M.move 1 (axis (M.r/2))
  rw [M.translate _ _ (by rw [norm_axis,abs_of_pos (half_pos M.positive)]; linarith [M.positive]),
    center_one,zero_add]

def inverseRay : Path origin origin where
  toFun t := M.project (M.restrictPush.symm (M.ray t))
  continuous_toFun := M.project.continuous.comp (M.restrictPush.symm.continuous.comp M.ray.continuous)
  source' := by rw [M.ray.source,M.inv_outer]; rfl
  target' := by rw [M.ray.target,M.inv_inner]; rfl

/-- Moving the inverse image of the axial ray forward traces the meridian
word at the marked end. The ray itself projects to the constant path. -/
theorem inverseRay_homotopic : M.inverseRay.Homotopic word.symm := by
  let S (u : I × I) := M.movingProject (u.1,M.restrictPush.symm (M.ray u.2))
  have hc := square_class M.inverseRay (Path.refl origin) word S
    (M.movingProject.continuous.comp (continuous_fst.prodMk
      (M.restrictPush.symm.continuous.comp (M.ray.continuous.comp continuous_snd))))
    (fun _ ↦ M.movingProject_zero _) (fun t ↦ by
      dsimp only [S]; rw [M.movingProject_one,M.restrictPush.apply_symm_apply]; rfl)
    (fun s ↦ by simp [S]) (fun s ↦ by simp [S])
  change 1 = cls word * cls M.inverseRay at hc
  have e : cls M.inverseRay = (cls word)⁻¹ := by
    calc
      cls M.inverseRay = (cls word)⁻¹ * (cls word * cls M.inverseRay) := by group
      _ = (cls word)⁻¹ := by rw [← hc,mul_one]
  apply Path.Homotopic.Quotient.eq.mp
  rw [Path.Homotopic.Quotient.mk_symm]
  exact congrArg CategoryTheory.End.asHom e

/-- The actual inverse return path, read in the two tunnel factors, is
homotopic inside the axes to the inverse boundary of the meridian square. -/
theorem inverseRay_axes :
    (M.inverseRay.map TunnelAxes.project.continuous).Homotopic TunnelAxes.boundary.symm :=
  M.inverseRay_homotopic.map TunnelAxes.project

end Model
end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.TypeIPush
