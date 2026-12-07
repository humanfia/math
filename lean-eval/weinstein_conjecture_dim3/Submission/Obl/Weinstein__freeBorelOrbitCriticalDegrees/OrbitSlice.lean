-- From this LOT tree, o064/x0166 at 150d5db, OrbitSlice.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, OrbitSlice.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.BorelLift

/-! A slice for a free orbit and its finite Borel chart. -/

noncomputable section

namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.ProjectiveCell.BorelLift

open Set Topology BorelCoordinates

variable {E V W : Type*} [TopologicalSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- This phase sends a nonzero complex coordinate to the positive real axis. -/
private def align (z : ℂ) := (‖z‖ : ℂ) / z

private theorem align_norm {z : ℂ} (hz : z ≠ 0) : ‖align z‖ = 1 := by
  rw [align,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]

private theorem align_mul {z : ℂ} (hz : z ≠ 0) : align z*z = (‖z‖:ℂ) :=
  div_mul_cancel₀ _ hz

variable (l : V →L[ℂ] ℂ)

def slice : Set (E × V) := {x | l x.2 ≠ 0 ∧ l x.2 = (‖l x.2‖:ℂ)}
def off : Set (E × V) := {x | l x.2 ≠ 0}

theorem off_open : IsOpen (off (E := E) l) := isOpen_ne_fun (l.continuous.comp continuous_snd) continuous_const

omit [TopologicalSpace E] in
theorem off_invariant (c : ℂ) (hc : ‖c‖ = 1) (x : E × V) (hx : x ∈ off l) : rotate c x ∈ off l := by
  change l (c • x.2) ≠ 0
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero (fun h => by simp [h] at hc) hx

variable (W)

theorem chart_open : IsOpen (block W (off (E := E) l)) :=
  project_open.isOpenMap _ ((off_open l).prod isOpen_univ)

private abbrev raw := project E V W ⁻¹' block W (off (E := E) l)

private def principal : C(raw (E := E) W l,slice (E := E) l × AuxSphere W) := by
  let z (a : raw (E := E) W l) := l a.val.1.2
  have zc : Continuous z := l.continuous.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
  have zn (a : raw (E := E) W l) : z a ≠ 0 := (project_mem (off_invariant l) a.val.1 a.val.2).mp a.property
  have hphase : Continuous (fun a : raw (E := E) W l => align (z a)) :=
    (Complex.continuous_ofReal.comp zc.norm).div zc zn
  let v (a : raw (E := E) W l) := rotate (align (z a)) a.val.1
  have hv (a : raw (E := E) W l) : v a ∈ slice l := by
    change l (align (z a) • a.val.1.2) ≠ 0 ∧ l (align (z a) • a.val.1.2) =
      (‖l (align (z a) • a.val.1.2)‖ : ℂ)
    rw [map_smul,smul_eq_mul,show l a.val.1.2 = z a from rfl,align_mul (zn a),Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    exact ⟨Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (zn a)),rfl⟩
  let w (a : raw (E := E) W l) := align (z a) • a.val.2.val
  have hw (a : raw (E := E) W l) : w a ∈ AuxSphere W := by
    change dist _ 0 = 1
    rw [dist_zero_right,norm_smul,align_norm (zn a),aux_norm,one_mul]
  exact ⟨fun a => (⟨v a,hv a⟩,⟨w a,hw a⟩),
    ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (hphase.smul (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))).subtype_mk _ |>.prodMk
      ((hphase.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)⟩

private def chartMap : C(slice (E := E) l × AuxSphere W,block W (off (E := E) l)) where
  toFun x := ⟨project E V W (x.1.val,x.2),⟨(x.1.val,x.2),⟨x.1.property.1,trivial⟩,rfl⟩⟩
  continuous_toFun := ((project E V W).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

private theorem chart_injective : Function.Injective (chartMap (E := E) W l) := by
  rintro ⟨x,w⟩ ⟨y,u⟩ he
  obtain ⟨c,hc,hr,hw⟩ := project_eq.mp (congrArg Subtype.val he)
  have hc' : c * l y.val.2 = l x.val.2 := by
    have h := congrArg (fun v : E × V => l v.2) hr
    change l (c • y.val.2) = l x.val.2 at h
    simpa only [map_smul,smul_eq_mul] using h
  have hn : ‖l y.val.2‖ = ‖l x.val.2‖ := by
    simpa only [norm_mul,hc,one_mul] using congrArg norm hc'
  have hyx := y.property.2.trans ((congrArg Complex.ofReal hn).trans x.property.2.symm)
  have h1 : c = 1 := mul_right_cancel₀ y.property.1 (hc'.trans (hyx.symm.trans (one_mul _).symm))
  subst c
  exact Prod.ext (Subtype.ext (by simpa [rotate] using hr.symm)) (Subtype.ext (by simpa using hw.symm))

private theorem principal_spec (a : raw (E := E) W l) :
    (chartMap W l (principal W l a)).val = project E V W a.val := by
  apply project_eq.mpr
  refine ⟨align (l a.val.1.2),align_norm ?_,rfl,rfl⟩
  exact (project_mem (off_invariant l) _ _).mp a.property

/-- Over a free orbit the finite Borel sphere remains as a genuine factor.
The physical slice requires only one complex coordinate to be nonzero. -/
def freeChart : (slice (E := E) l × AuxSphere W) ≃ₜ block W (off (E := E) l) := by
  let q := (block W (off (E := E) l)).restrictPreimage (project E V W)
  have hq : IsQuotientMap q := (project_open.restrictPreimage _).isQuotientMap
  let inv := descend q hq (principal W l) (fun a b h => chart_injective W l
    (Subtype.ext ((principal_spec W l a).trans ((congrArg Subtype.val h).trans (principal_spec W l b).symm))))
  have right (z : block W (off (E := E) l)) : chartMap W l (inv z) = z := by
    obtain ⟨a,rfl⟩ := hq.surjective z
    apply Subtype.ext
    dsimp only [inv]
    rw [descend_eq]
    exact principal_spec W l a
  exact ⟨⟨chartMap W l,inv,fun a => chart_injective W l (right _),right⟩,(chartMap W l).continuous,inv.continuous⟩

section Linear

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The imaginary part of the phase coordinate is a real linear slice equation. -/
def sliceForm : E₀ × V →L[ℝ] ℝ :=
  Complex.imCLM.comp ((l.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ E₀ V))

def positiveSlice : Set (sliceForm (E₀ := E₀) l).ker := {x | 0 < (l x.val.2).re}

theorem positiveSlice_open : IsOpen (positiveSlice (E₀ := E₀) l) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (l.continuous.comp
    (continuous_snd.comp continuous_subtype_val)))

private theorem real_pos {z : ℂ} : (z ≠ 0 ∧ z = (‖z‖:ℂ)) ↔ z.im = 0 ∧ 0 < z.re := by
  constructor
  · rintro ⟨hn,he⟩
    exact ⟨(congrArg Complex.im he).trans rfl,(congrArg Complex.re he).trans_gt (norm_pos_iff.mpr hn)⟩
  · rintro ⟨him,hre⟩
    have he : z = (z.re:ℂ) := Complex.ext rfl (by simpa using him)
    have hn : ‖z‖ = z.re := by conv_lhs => rw [he,Complex.norm_real,Real.norm_of_nonneg hre.le]
    exact ⟨fun h => (ne_of_gt hre) (by simp [h]),hn.symm ▸ he⟩

/-- The positive slice is an open set in its linear hyperplane. -/
def linearSlice : slice (E := E₀) l ≃ₜ positiveSlice (E₀ := E₀) l where
  toFun x :=
    let hx := real_pos.mp x.property
    ⟨⟨x.val,hx.1⟩,hx.2⟩
  invFun y := ⟨y.val.val,real_pos.mpr ⟨y.val.property,y.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem transverse_phase (x : slice (E := E₀) l) : sliceForm (E₀ := E₀) l (0,Complex.I • x.val.2) ≠ 0 := by
  change (l (Complex.I • x.val.2)).im ≠ 0
  rw [map_smul,smul_eq_mul,Complex.mul_im]
  simpa using (real_pos.mp x.property).2.ne'

end Linear

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.ProjectiveCell.BorelLift
