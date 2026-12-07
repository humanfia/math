import Submission.Lib.CWCellInduction

noncomputable section

namespace Submission.Obl.dsol_m_finite_cw_chain_comparison_principle

open CategoryTheory CategoryTheory.Limits Topology Metric Set
open Submission.Lib.CellAttachment

/-- A radial norm whose unit sphere is visibly two copies of a disk. -/
def doubleNorm {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ := |x 0| + ‖Fin.tail x‖

lemma doubleNorm_nonneg {n : ℕ} (x : Fin (n + 1) → ℝ) : 0 ≤ doubleNorm x :=
  add_nonneg (abs_nonneg _) (norm_nonneg _)

lemma doubleNorm_eq_zero_iff {n : ℕ} (x : Fin (n + 1) → ℝ) :
    doubleNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h₀ : x 0 = 0 := abs_eq_zero.mp (by
      have := norm_nonneg (Fin.tail x)
      dsimp [doubleNorm] at h
      linarith [abs_nonneg (x 0)])
    have ht : Fin.tail x = 0 := norm_eq_zero.mp (by
      dsimp [doubleNorm] at h
      rw [h₀, abs_zero, zero_add] at h
      exact h)
    funext i
    exact Fin.cases h₀ (fun j => congrFun ht j) i
  · rintro rfl
    have ht : Fin.tail (0 : Fin (n + 1) → ℝ) = 0 := rfl
    simp [doubleNorm, ht]

lemma doubleNorm_smul {n : ℕ} (r : ℝ) (x : Fin (n + 1) → ℝ) :
    doubleNorm (r • x) = |r| * doubleNorm x := by
  have ht : Fin.tail (r • x) = r • Fin.tail x := rfl
  simp only [doubleNorm, Pi.smul_apply, smul_eq_mul, abs_mul, ht, norm_smul,
    Real.norm_eq_abs, mul_add]

lemma continuous_doubleNorm (n : ℕ) : Continuous (doubleNorm (n := n)) :=
  (continuous_apply 0).abs.add (f := fun x : Fin (n + 1) → ℝ => |x 0|)
    (g := fun x : Fin (n + 1) → ℝ => ‖Fin.tail x‖) (continuous_pi fun i => continuous_apply i.succ).norm

abbrev doubleDisk (n : ℕ) : TopCat := TopCat.of {x : Fin (n + 1) → ℝ // doubleNorm x = 1}

lemma doubleDisk_ne_zero {n : ℕ} (x : doubleDisk n) : x.1 ≠ 0 := by
  intro h
  have hz := (doubleNorm_eq_zero_iff x.1).mpr h
  linarith [x.2]

lemma doubleNorm_pos {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ≠ 0) :
    0 < doubleNorm x :=
  lt_of_le_of_ne (doubleNorm_nonneg x) (Ne.symm fun h => hx ((doubleNorm_eq_zero_iff x).mp h))

/-- Radial rescaling identifies the double disk with the specified maximum-norm sphere. -/
def doubleDiskHomeoBoundary (n : ℕ) : doubleDisk n ≃ₜ boundary (n + 1) where
  toFun x := ⟨‖x.1‖⁻¹ • x.1, by
    rw [mem_sphere_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (doubleDisk_ne_zero x))]⟩
  invFun y := ⟨(doubleNorm y.1)⁻¹ • y.1, by
    have hy : y.1 ≠ 0 := by
      intro h
      have := y.2
      simp [h] at this
    rw [doubleNorm_smul, abs_inv, abs_of_pos (doubleNorm_pos hy),
      inv_mul_cancel₀ (doubleNorm_pos hy).ne']⟩
  left_inv x := by
    apply Subtype.ext
    dsimp
    rw [doubleNorm_smul, abs_inv, abs_norm, x.2, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (doubleDisk_ne_zero x)), one_smul]
  right_inv y := by
    apply Subtype.ext
    have hy : y.1 ≠ 0 := by
      intro h
      have := y.2
      simp [h] at this
    have hyn : ‖y.1‖ = 1 := by simpa only [mem_sphere_iff_norm, sub_zero] using y.2
    dsimp
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (doubleNorm_pos hy), hyn,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ (doubleNorm_pos hy).ne', one_smul]
  continuous_toFun :=
    ((continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (doubleDisk_ne_zero x))).smul
      continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hy : ∀ y : boundary (n + 1), doubleNorm y.1 ≠ 0 := by
      intro y h
      have hz := (doubleNorm_eq_zero_iff y.1).mp h
      have := y.2
      simp [hz] at this
    exact ((((continuous_doubleNorm n).comp continuous_subtype_val).inv₀ hy).smul
      continuous_subtype_val).subtype_mk _

lemma disk_norm_le {n : ℕ} (x : disk n) : ‖x.1‖ ≤ 1 := by
  simpa only [mem_closedBall, dist_zero_right] using x.2

def upperDisk (n : ℕ) : disk n ⟶ doubleDisk n :=
  TopCat.ofHom ⟨fun x => ⟨Fin.cons (1 - ‖x.1‖) x.1, by
    simp only [doubleNorm, Fin.cons_zero, Fin.tail_cons,
      abs_of_nonneg (sub_nonneg.mpr (disk_norm_le x))]
    ring⟩, by
    apply Continuous.subtype_mk
    exact (continuous_const.sub continuous_subtype_val.norm).finCons
      continuous_subtype_val⟩

def lowerDisk (n : ℕ) : disk n ⟶ doubleDisk n :=
  TopCat.ofHom ⟨fun x => ⟨Fin.cons (-(1 - ‖x.1‖)) x.1, by
    simp only [doubleNorm, Fin.cons_zero, Fin.tail_cons, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr (disk_norm_le x))]
    ring⟩, by
    apply Continuous.subtype_mk
    exact (continuous_const.sub continuous_subtype_val.norm).neg.finCons
      continuous_subtype_val⟩

lemma doubleDisk_comm (n : ℕ) :
    boundaryInclusion n ≫ upperDisk n = boundaryInclusion n ≫ lowerDisk n := by
  ext x i
  have hx : ‖x.1‖ = 1 := by simpa only [mem_sphere_iff_norm, sub_zero] using x.2
  change (Fin.cons (1 - ‖x.1‖) x.1 : Fin (n + 1) → ℝ) i =
    (Fin.cons (-(1 - ‖x.1‖)) x.1 : Fin (n + 1) → ℝ) i
  rw [hx]
  norm_num

def doubleDiskPresentation (n : ℕ) : C(disk n ⊕ disk n, doubleDisk n) where
  toFun := Sum.elim (upperDisk n) (lowerDisk n)
  continuous_toFun := (upperDisk n).hom.continuous.sumElim (lowerDisk n).hom.continuous

lemma doubleDiskPresentation_surjective (n : ℕ) :
    Function.Surjective (doubleDiskPresentation n) := by
  intro y
  have hy : |y.1 0| + ‖Fin.tail y.1‖ = 1 := y.2
  let x : disk n := ⟨Fin.tail y.1, by
    rw [mem_closedBall, dist_zero_right]
    linarith [abs_nonneg (y.1 0)]⟩
  by_cases h : 0 ≤ y.1 0
  · refine ⟨Sum.inl x, Subtype.ext ?_⟩
    change Fin.cons (1 - ‖Fin.tail y.1‖) (Fin.tail y.1) = y.1
    have he : 1 - ‖Fin.tail y.1‖ = y.1 0 := by rw [abs_of_nonneg h] at hy; linarith
    rw [he, Fin.cons_self_tail]
  · refine ⟨Sum.inr x, Subtype.ext ?_⟩
    change Fin.cons (-(1 - ‖Fin.tail y.1‖)) (Fin.tail y.1) = y.1
    have he : -(1 - ‖Fin.tail y.1‖) = y.1 0 := by
      rw [abs_of_neg (lt_of_not_ge h)] at hy
      linarith
    rw [he, Fin.cons_self_tail]

lemma doubleDisk_compact (n : ℕ) : CompactSpace (doubleDisk n) := by
  apply isCompact_univ_iff.mp
  rw [← Set.range_eq_univ.mpr (doubleDiskPresentation_surjective n)]
  exact isCompact_range (doubleDiskPresentation n).continuous

lemma doubleDiskPresentation_quotient (n : ℕ) : IsQuotientMap (doubleDiskPresentation n) :=
  (doubleDiskPresentation n).continuous.isClosedMap.isQuotientMap
    (doubleDiskPresentation n).continuous (doubleDiskPresentation_surjective n)

lemma upperDisk_injective (n : ℕ) : Function.Injective (upperDisk n) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : doubleDisk n => Fin.tail z.1) h

lemma lowerDisk_injective (n : ℕ) : Function.Injective (lowerDisk n) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : doubleDisk n => Fin.tail z.1) h

lemma upperDisk_eq_lowerDisk {n : ℕ} {x y : disk n}
    (h : upperDisk n x = lowerDisk n y) : x = y ∧ x.1 ∈ sphere 0 1 := by
  have ht : x.1 = y.1 := congrArg (fun z : doubleDisk n => Fin.tail z.1) h
  have he : x = y := Subtype.ext ht
  subst y
  refine ⟨rfl, ?_⟩
  have h₀ : 1 - ‖x.1‖ = -(1 - ‖x.1‖) :=
    congrArg (fun z : doubleDisk n => z.1 0) h
  rw [mem_sphere_iff_norm, sub_zero]
  linarith

section Pushout

variable (n : ℕ) (s : PushoutCocone (boundaryInclusion n) (boundaryInclusion n))

def doubleDiskCoconeMap : C(disk n ⊕ disk n, s.pt) where
  toFun := Sum.elim s.inl s.inr
  continuous_toFun := s.inl.hom.continuous.sumElim s.inr.hom.continuous

lemma doubleDiskCoconeMap_cross (x y : disk n) (h : upperDisk n x = lowerDisk n y) :
    s.inl x = s.inr y := by
  obtain ⟨rfl, hx⟩ := upperDisk_eq_lowerDisk h
  exact ConcreteCategory.congr_hom s.condition ⟨x.1, hx⟩

lemma doubleDiskCoconeMap_fibers (x y : disk n ⊕ disk n)
    (h : doubleDiskPresentation n x = doubleDiskPresentation n y) :
    doubleDiskCoconeMap n s x = doubleDiskCoconeMap n s y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg (fun z => s.inl z) (upperDisk_injective n h)
    | inr y => exact doubleDiskCoconeMap_cross n s x y h
  | inr x =>
    cases y with
    | inl y => exact (doubleDiskCoconeMap_cross n s y x h.symm).symm
    | inr y => exact congrArg (fun z => s.inr z) (lowerDisk_injective n h)

end Pushout

/-- The two hemispheres are an actual pushout of the standard boundary inclusion. -/
lemma doubleDisk_isPushout (n : ℕ) :
    IsPushout (boundaryInclusion n) (boundaryInclusion n) (upperDisk n) (lowerDisk n) where
  w := doubleDisk_comm n
  isColimit' := ⟨PushoutCocone.isColimitAux'
    (PushoutCocone.mk _ _ (doubleDisk_comm n)) (fun s => by
      let q := doubleDiskPresentation_quotient n
      let g := doubleDiskCoconeMap n s
      let hg := doubleDiskCoconeMap_fibers n s
      let d := Submission.Lib.CWCellInduction.quotientDesc q g hg
      have hd (x : disk n ⊕ disk n) : d (doubleDiskPresentation n x) = g x :=
        Submission.Lib.CWCellInduction.quotientDesc_comp q g hg x
      refine ⟨TopCat.ofHom d, ?_, ?_, ?_⟩
      · ext x
        exact hd (Sum.inl x)
      · ext x
        exact hd (Sum.inr x)
      · intro m hm₁ hm₂
        ext x
        obtain ⟨y, rfl⟩ := doubleDiskPresentation_surjective n x
        change m (doubleDiskPresentation n y) = d (doubleDiskPresentation n y)
        rw [hd]
        cases y with
        | inl y => exact ConcreteCategory.congr_hom hm₁ y
        | inr y => exact ConcreteCategory.congr_hom hm₂ y)⟩

def doubleDiskSquare (n : ℕ) : Square where
  dim := n
  base := disk n
  space := doubleDisk n
  compact_base := inferInstance
  t2_base := inferInstance
  metrizable_base := inferInstance
  compact_space := doubleDisk_compact n
  t2_space := inferInstance
  metrizable_space := inferInstance
  attaching := boundaryInclusion n
  inclusion := upperDisk n
  characteristic := lowerDisk n
  isPushout := doubleDisk_isPushout n

end Submission.Obl.dsol_m_finite_cw_chain_comparison_principle
