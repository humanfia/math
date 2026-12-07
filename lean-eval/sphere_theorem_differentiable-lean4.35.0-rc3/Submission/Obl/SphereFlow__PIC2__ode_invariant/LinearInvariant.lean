import Submission.Obl.SphereFlow__PIC2__ode_invariant.Algebra

namespace Submission.Obl.SphereFlow__PIC2__ode_invariant

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded linear projection whose range is preserved by the vector field also has
its range preserved by every solution. The proof estimates the complementary projection
by Gronwall on the compact image of the solution and its projection. -/
lemma ode_projection_invariant (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x)
    (F : E → E) (hF : LocallyLipschitz F)
    (hFP : ∀ x, P x = x → P (F x) = F x)
    (u : ℝ → E) (T : ℝ) (hu0 : P (u 0) = u 0)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F (u t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, P (u t) = u t := by
  let D : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P
  have huc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
  let K : Set E := u '' Icc 0 T ∪ (fun t => P (u t)) '' Icc 0 T
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn huc).union
      (isCompact_Icc.image_of_continuousOn (P.continuous.comp_continuousOn huc))
  obtain ⟨L, hL⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  have hD : ∀ x, D x = x - P x := fun x => rfl
  have hD0 : D (u 0) = 0 := by rw [hD, hu0, sub_self]
  have hDc : ContinuousOn (fun t => D (u t)) (Icc 0 T) :=
    D.continuous.comp_continuousOn huc
  have hDd : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun t => D (u t)) (D (F (u t))) (Ici t) t := by
    intro t ht
    have hd := D.hasFDerivAt.comp_hasDerivWithinAt t (hu t ⟨ht.1, ht.2.le⟩)
    apply hd.mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  have hDb : ∀ t ∈ Ico 0 T,
      ‖D (F (u t))‖ ≤ (‖D‖ * L) * ‖D (u t)‖ := by
    intro t ht
    have h1 : u t ∈ K := Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    have h2 : P (u t) ∈ K := Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    have hzero : D (F (P (u t))) = 0 := by
      rw [hD, hFP _ (hP _), sub_self]
    calc
      ‖D (F (u t))‖ = ‖D (F (u t) - F (P (u t)))‖ := by rw [map_sub, hzero, sub_zero]
      _ ≤ ‖D‖ * ‖F (u t) - F (P (u t))‖ := D.le_opNorm _
      _ ≤ ‖D‖ * (L * ‖u t - P (u t)‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hL.dist_le_mul _ h1 _ h2)
          (norm_nonneg _)
      _ = (‖D‖ * L) * ‖D (u t)‖ := by rw [hD, mul_assoc]
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hDc hDd hD0 hDb
  intro t ht
  exact (sub_eq_zero.mp (by simpa only [hD] using hz t ht)).symm

/-- In finite dimension every invariant linear subspace is invariant along solutions
of a locally Lipschitz differential equation. -/
lemma ode_submodule_invariant [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (F : E → E) (hF : LocallyLipschitz F)
    (hFS : ∀ x ∈ S, F x ∈ S) (u : ℝ → E) (T : ℝ) (hu0 : u 0 ∈ S)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F (u t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, u t ∈ S := by
  obtain ⟨W, hW⟩ := S.exists_isCompl
  let P : E →L[ℝ] E := (S.projection W hW).toContinuousLinearMap
  have hPmem : ∀ x, P x ∈ S := S.projection_apply_mem hW
  have hPid : ∀ x ∈ S, P x = x := fun x hx => S.projection_apply_of_mem_left hW hx
  have hinv := ode_projection_invariant P (fun x => hPid _ (hPmem x)) F hF
    (fun x hx => hPid _ (hFS _ (hx ▸ hPmem x))) u T (hPid _ hu0) hu
  intro t ht
  exact hinv t ht ▸ hPmem (u t)

noncomputable def algebraicSubmodule (n : ℕ) : Submodule ℝ (Tensor n) where
  carrier := {R | Algebraic R}
  zero_mem' := algebraic_zero
  add_mem' := Algebraic.add
  smul_mem' c _ h := h.smul c

lemma contDiff_Q (n : ℕ) : ContDiff ℝ 1 (@Q n) := by
  unfold Q
  apply contDiff_pi.mpr; intro i
  apply contDiff_pi.mpr; intro j
  apply contDiff_pi.mpr; intro k
  apply contDiff_pi.mpr; intro l
  apply ContDiff.sum; intro p _
  apply ContDiff.sum; intro q _
  fun_prop

lemma algebraic_ode_invariant {n : ℕ} (R : ℝ → Tensor n) (T : ℝ)
    (hR0 : Algebraic (R 0))
    (hR : ∀ t ∈ Icc 0 T, HasDerivWithinAt R (Q (R t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, Algebraic (R t) :=
  ode_submodule_invariant (algebraicSubmodule n) Q (contDiff_Q n).locallyLipschitz
    (fun _ h => h.quadratic) R T hR0 hR

end Submission.Obl.SphereFlow__PIC2__ode_invariant
