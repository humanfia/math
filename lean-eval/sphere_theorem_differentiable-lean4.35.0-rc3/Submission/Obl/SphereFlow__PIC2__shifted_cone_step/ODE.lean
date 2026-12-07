import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__PIC2__shifted_cone_step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Invariant (f : E → E) (F : Set E) : Prop :=
  ∀ (R : ℝ → E) (T : ℝ), R 0 ∈ F →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt R (f (R t)) (Icc 0 T) t) →
    ∀ t ∈ Icc 0 T, R t ∈ F

lemma derivWithin_Icc_right {R : ℝ → E} {v : E} {a b t : ℝ}
    (h : HasDerivWithinAt R v (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt R v (Ici t) t :=
  h.mono_of_mem_nhdsWithin <|
    Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

lemma subspace_mem_of_deriv [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (f : E → E) (hf : LocallyLipschitz f)
    (hV : ∀ x ∈ V, f x ∈ V) {R : ℝ → E} {a b : ℝ}
    (hRa : R a ∈ V)
    (hR : ∀ t ∈ Icc a b, HasDerivWithinAt R (f (R t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, R t ∈ V := by
  intro t ht
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional V
  let P : E →L[ℝ] E := V.subtypeL.comp p
  let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P
  have hP (x : E) : P x ∈ V := (p x).property
  have hL (x : E) (hx : x ∈ V) : L x = 0 := by
    have hx' := congrArg (fun z : V => (z : E)) (hp ⟨x, hx⟩)
    change x - (p x : E) = 0
    exact sub_eq_zero.mpr hx'.symm
  have hc : ContinuousOn R (Icc a b) := fun u hu => (hR u hu).continuousWithinAt
  have hcomp : IsCompact (R '' Icc a b ∪ P '' (R '' Icc a b)) :=
    (isCompact_Icc.image_of_continuousOn hc).union
      ((isCompact_Icc.image_of_continuousOn hc).image P.continuous)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp
    hf.locallyLipschitzOn
  have hb (u : ℝ) (hu : u ∈ Ico a b) :
      ‖L (f (R u))‖ ≤ (‖L‖ * K) * ‖L (R u)‖ := by
    have hmem : R u ∈ R '' Icc a b := mem_image_of_mem _ ⟨hu.1, hu.2.le⟩
    have hz : L (f (P (R u))) = 0 := hL _ (hV _ (hP _))
    calc
      ‖L (f (R u))‖ = ‖L (f (R u) - f (P (R u)))‖ := by rw [map_sub, hz, sub_zero]
      _ ≤ ‖L‖ * ‖f (R u) - f (P (R u))‖ := L.le_opNorm _
      _ ≤ ‖L‖ * ((K : ℝ) * ‖R u - P (R u)‖) := by
        gcongr
        exact hK.norm_sub_le (mem_union_left _ hmem)
          (mem_union_right _ (mem_image_of_mem _ hmem))
      _ = (‖L‖ * K) * ‖L (R u)‖ := by
        change ‖L‖ * ((K : ℝ) * ‖R u - P (R u)‖) =
          (‖L‖ * K) * ‖R u - P (R u)‖
        ring
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun u => L (R u)) (f' := fun u => L (f (R u)))
    (L.continuous.comp_continuousOn hc)
    (fun u hu => L.hasFDerivAt.comp_hasDerivWithinAt u
      (derivWithin_Icc_right (hR u ⟨hu.1, hu.2.le⟩) hu))
    (hL _ hRa) hb t ht
  have heq : R t = P (R t) := sub_eq_zero.mp hz
  exact heq ▸ hP (R t)

lemma subspace_invariant [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (f : E → E) (hf : LocallyLipschitz f)
    (hV : ∀ x ∈ V, f x ∈ V) : Invariant f V := by
  intro R T hR0 hR
  exact subspace_mem_of_deriv V f hf hV hR0 hR

lemma equilibrium_invariant [FiniteDimensional ℝ E]
    (f : E → E) (hf : LocallyLipschitz f) (hf0 : f 0 = 0) :
    Invariant f {0} := by
  simpa using subspace_invariant (⊥ : Submodule ℝ E) f hf (by simpa [hf0])

end Submission.Obl.SphereFlow__PIC2__shifted_cone_step
