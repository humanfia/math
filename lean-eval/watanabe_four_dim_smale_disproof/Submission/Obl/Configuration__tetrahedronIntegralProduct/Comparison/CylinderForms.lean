-- Adapted from o003/x0014, 91407c4, Submission/Obl/Disk__nontrivialFundamentalGroup/CylinderForms.lean.
import Mathlib

/-!
# Integration of forms along the homotopy parameter

The time component of a closed form on `ℝ × X` has spatial exterior derivative
equal to the time derivative of its restriction to a slice. Integrating the
identity gives a primitive for the difference of the endpoint restrictions.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms

open Set Filter Topology MeasureTheory ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Covectors (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :=
  X [⋀^Fin k]→L[ℝ] ℝ

/-- Restriction of an alternating tensor to spatial tangent vectors. -/
def horizontal (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :
    Covectors (ℝ × X) k →L[ℝ] Covectors X k :=
  compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ X)

/-- Insert the time tangent vector and restrict the remaining slots to space. -/
def temporal (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :
    Covectors (ℝ × X) (k+1) →L[ℝ] Covectors X k :=
  horizontal X k ∘L ContinuousLinearMap.apply ℝ _ (1,0) ∘L curryLeftLI.toContinuousLinearMap

private theorem removeNth_cons_succ {A : Type*} {k : ℕ} (i : Fin (k+1)) (x : A) (v : Fin (k+1) → A) :
    i.succ.removeNth (α := fun _ ↦ A) (Fin.cons x v) = Fin.cons (α := fun _ ↦ A) x (i.removeNth v) := by
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [Fin.removeNth]

/-- The time component of the alternated derivative is the time derivative
of the horizontal component minus the horizontal derivative of the time
component. This is an identity of linear maps at a point. -/
theorem temporal_alternatize {k : ℕ} (A : (ℝ × X) →L[ℝ] Covectors (ℝ × X) (k+1)) :
    temporal X (k+1) (alternatizeUncurryFin A) =
      horizontal X (k+1) (A (1,0)) -
        alternatizeUncurryFin (temporal X k ∘L A ∘L ContinuousLinearMap.inr ℝ ℝ X) := by
  ext v
  let w (i : Fin (k+1)) : ℝ × X := (0, v i)
  change alternatizeUncurryFin A (Fin.cons (1,0) w) =
    (A (1,0)) w - alternatizeUncurryFin (temporal X k ∘L A ∘L ContinuousLinearMap.inr ℝ ℝ X) v
  rw [alternatizeUncurryFin_apply, alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons,
    Fin.val_succ, Fin.cons_succ, removeNth_cons_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib]
  rfl

theorem hasDerivAt_horizontal_of_closed {k : ℕ} {a : (ℝ × X) → Covectors (ℝ × X) (k+1)}
    {t : ℝ} {x : X} (ha : DifferentiableAt ℝ a (t,x)) (hc : extDeriv a (t,x) = 0) :
    HasDerivAt (fun s ↦ horizontal X (k+1) (a (s,x)))
      (extDeriv (fun y ↦ temporal X k (a (t,y))) x) t := by
  have hDx := (temporal X k).hasFDerivAt.comp x
    (ha.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  have htime : HasDerivAt (fun s : ℝ ↦ (s,x)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have ht := (horizontal X (k+1)).hasFDerivAt.comp_hasDerivAt t
    (ha.hasFDerivAt.comp_hasDerivAt t htime)
  have h := temporal_alternatize (fderiv ℝ a (t,x))
  change temporal X (k+1) (extDeriv a (t,x)) = _ at h
  rw [hc, _root_.map_zero] at h
  change HasDerivAt _ (alternatizeUncurryFin (fderiv ℝ ((temporal X k) ∘ a ∘ Prod.mk t) x)) t
  rw [hDx.fderiv, ← sub_eq_zero.mp h.symm]
  exact ht

private theorem contDiff_tube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × ℝ → F} {x : X} {a b : ℝ} (n : ℕ)
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ f (x,t)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ n f (U ×ˢ uIcc a b) := by
  let W := {w | ContDiffAt ℝ n f w}
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun w hw ↦
    (show ContDiffAt ℝ n f w from hw).eventually (by simp)
  have hsub : ({x} : Set X) ×ˢ uIcc a b ⊆ W := by
    rintro ⟨x',t⟩ ⟨hx', ht⟩
    obtain rfl : x' = x := hx'
    exact contDiffAt_infty.mp (hf t ht) n
  obtain ⟨U,V,hU,_,hx,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_uIcc hW hsub
  exact ⟨U,hU,hx rfl,fun w hw ↦
    (show ContDiffAt ℝ n f w from hUV ⟨hw.1,hV hw.2⟩).contDiffWithinAt⟩

theorem contDiffAt_intervalIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × ℝ → F} {x : X} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffAt ℝ ∞ (fun y ↦ ∫ t in a..b, f (y,t)) x := by
  refine contDiffAt_infty.mpr fun n ↦ ?_
  obtain ⟨U,hU,hx,h⟩ := contDiff_tube n hf
  exact (ContDiffOn.parametric_intervalIntegral (f := fun y t ↦ f (y,t)) hU h).contDiffAt
    (hU.mem_nhds hx)

/-- Integral of the component containing the cylinder direction. -/
def homotopyIntegral {k : ℕ} (f : (ℝ × X) → Covectors (ℝ × X) (k+1)) (a b : ℝ) :
    X → Covectors X k := fun x ↦ ∫ t in a..b, temporal X k (f (t,x))

theorem contDiffAt_homotopyIntegral {k : ℕ} {f : (ℝ × X) → Covectors (ℝ × X) (k+1)}
    {a b : ℝ} {x : X} (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ f (t,x)) :
    ContDiffAt ℝ ∞ (homotopyIntegral f a b) x := by
  apply contDiffAt_intervalIntegral (f := fun w : X × ℝ ↦ temporal X k (f w.swap))
  intro t ht
  exact (temporal X k).contDiff.contDiffAt.comp _ ((hf t ht).comp (x,t) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))

/-- For a closed cylinder form, the exterior derivative of its homotopy
integral is the difference of the two endpoint forms. -/
theorem extDeriv_homotopyIntegral {k : ℕ} {f : (ℝ × X) → Covectors (ℝ × X) (k+1)}
    {a b : ℝ} {x : X} (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ f (t,x))
    (hc : ∀ t ∈ uIcc a b, extDeriv f (t,x) = 0) :
    extDeriv (homotopyIntegral f a b) x =
      horizontal X (k+1) (f (b,x)) - horizontal X (k+1) (f (a,x)) := by
  let g (w : X × ℝ) := temporal X k (f w.swap)
  have hg (t : ℝ) (ht : t ∈ uIcc a b) : ContDiffAt ℝ ∞ g (x,t) :=
    (temporal X k).contDiff.contDiffAt.comp _ ((hf t ht).comp (x,t) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))
  obtain ⟨U,hU,hx,hgU⟩ := contDiff_tube 1 hg
  have hD := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := fun y t ↦ g (y,t)) (hU.mem_nhds hx) hgU
  let D (t : ℝ) := fderiv ℝ (fun y ↦ g (y,t)) x
  have hDc : ContinuousOn D (uIcc a b) := by
    intro t ht
    have h := ((temporal X k).contDiff.contDiffAt.comp (t,x) (hf t ht)).fderiv
      (f := fun u y ↦ temporal X k (f (u,y))) (g := fun _ ↦ x)
      (m := 0) contDiffAt_const (by simp)
    exact h.continuousAt.continuousWithinAt
  have hDi := ContinuousOn.intervalIntegrable (E := X →L[ℝ] Covectors X k) (μ := volume) hDc
  let alt := alternatizeUncurryFinCLM ℝ X ℝ (n := k)
  change alt (fderiv ℝ (fun y ↦ ∫ t in a..b, g (y,t)) x) = _
  rw [hD.fderiv]
  change alt (∫ t in a..b, D t) = _
  refine (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) alt hDi).symm.trans ?_
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_horizontal_of_closed ((hf t ht).differentiableAt (by simp)) (hc t ht))
    (ContinuousOn.intervalIntegrable (E := Covectors X (k+1)) (μ := volume) (alt.continuous.comp_continuousOn hDc))

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms
