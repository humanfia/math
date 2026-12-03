import Submission.Obl.Root.BoxLocalDegree
import Submission.Obl.Root.NormalizationBoundary

/-! Finite-dimensional continuation from the identity, proved through weighted integrals. -/

open Set MeasureTheory Metric
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.BoxHomotopy

variable {n : ℕ}

/-- A continuous homotopy starting at the identity has a zero at its final time,
provided all its zeros stay in a uniformly bounded region. -/
theorem exists_zero_of_homotopy_id
    (F : (Fin (n+1) → ℝ) → (Fin n → ℝ)) (hF : Continuous F)
    (h0 : ∀ x : Fin n → ℝ, F (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 x) = x)
    (R : ℝ)
    (hbound : ∀ z : Fin (n+1) → ℝ, z 0 ∈ Icc (0 : ℝ) 1 →
      F z = 0 → ‖Fin.tail z‖ ≤ R) :
    ∃ x : Fin n → ℝ, F (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 x) = 0 := by
  by_contra hfinal
  push Not at hfinal
  have hR : 0 ≤ R := by
    have h := hbound (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 0)
      (by simp) (h0 0)
    simpa only [Fin.tail_cons, norm_zero] using h
  let r : ℝ := R + 1
  have hr : 0 < r := by dsimp [r]; linarith
  let S : Set (Fin (n+1) → ℝ) :=
    cylinder n r ∩ {z | z 0 = 1 ∨ ‖Fin.tail z‖ = r}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right ((isClosed_eq (continuous_apply 0) continuous_const).union
      (isClosed_eq continuous_tail.norm continuous_const))
  have hnonzero : ∀ z ∈ S, F z ≠ 0 := by
    rintro z ⟨hz, ht | hn⟩ heq
    · apply hfinal (Fin.tail z)
      rw [← Fin.cons_self_tail z, ht] at heq
      exact heq
    · have hb := hbound z (mem_cylinder_iff.mp hz).1 heq
      rw [hn] at hb
      dsimp [r] at hb
      linarith
  obtain ⟨δ, hδ, hgap⟩ :=
    NormalizationBounds.compact_nonzero_norm_lower_bound hS hF.continuousOn hnonzero
  let ε : ℝ := min δ r / 4
  have hε : 0 < ε := div_pos (lt_min hδ hr) (by norm_num)
  have hεδ : 4*ε ≤ δ := by dsimp [ε]; linarith [min_le_left δ r]
  have hεr : 4*ε ≤ r := by dsimp [ε]; linarith [min_le_right δ r]
  obtain ⟨G, hG, hclose⟩ := exists_smooth_approx_on_compact hF
    (isCompact_Icc : IsCompact (cylinder n r)) hε
  have hG2 : ContDiff ℝ 2 G := hG.of_le (by decide)
  have hGgap : ∀ z ∈ S, ε ≤ ‖G z‖ := by
    intro z hz
    have he := hclose z hz.1
    have hg := hgap z hz
    have h := norm_sub_norm_le (F z) (G z)
    rw [norm_sub_rev] at h
    linarith
  obtain ⟨ρ, hρ, hρzero, hmass⟩ := exists_degree_weight (n := n) hε (by linarith : ε ≤ r)
  have hinit : degreeIntegral ρ
      (fun x => G (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 x))
      (fun _ => -r) (fun _ => r) = ∫ x in cube n r, ρ x := by
    apply degreeIntegral_eq_id_of_close hρ hr.le (by linarith) hρzero
      (hG2.comp (contDiff_cons_time 0))
    intro x hx
    have he := hclose (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 x)
      (cons_mem_cylinder (by norm_num : (0 : ℝ) ∈ Icc 0 1) hx)
    simpa only [h0, Function.comp_def] using he.le
  have hend : degreeIntegral ρ
      (fun x => G (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 x))
      (fun _ => -r) (fun _ => r) = 0 := by
    apply degreeIntegral_eq_zero_of_weight_zero
    intro x hx
    apply hρzero
    exact hGgap _ ⟨cons_mem_cylinder (by simp) hx, Or.inl rfl⟩
  have hab := cylinderLower_le_upper (n := n) hr.le
  have hside (i : Fin (n+1)) (hi : i ≠ 0) (x : Fin n → ℝ)
      (hx : x ∈ Icc ((cylinderLower n r) ∘ i.succAbove)
        ((cylinderUpper n r) ∘ i.succAbove))
      (c : ℝ) (hc : c ∈ Icc (cylinderLower n r i) (cylinderUpper n r i))
      (hcr : |c| = r) : ρ (G (i.insertNth c x)) = 0 := by
    apply hρzero
    apply hGgap
    exact ⟨face_mem_cylinder hc hx, Or.inr (side_face_tail_norm hr.le hi hc hcr hx)⟩
  have hinv := degreeIntegral_eq_of_smooth_homotopy hρ hG2
    (fun _ => -r) (fun _ => r) (fun _ => neg_le_self hr.le) (by
      intro i hi x hx
      have ha : |cylinderLower n r i| = r := by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        simp [cylinderLower, abs_of_nonneg hr.le]
      have hb : |cylinderUpper n r i| = r := by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        simp [cylinderUpper, abs_of_nonneg hr.le]
      exact ⟨hside i hi x hx _ (left_mem_Icc.mpr (hab i)) ha,
        hside i hi x hx _ (right_mem_Icc.mpr (hab i)) hb⟩)
  rw [hend, hinit] at hinv
  exact (ne_of_gt hmass) hinv.symm

/-- Continuation on any finite-dimensional real normed space. Only continuity for
times in the unit interval is required. -/
theorem exists_zero_of_continuous_homotopy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ℝ → E → E)
    (hF : ContinuousOn (fun z : ℝ × E => F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ univ))
    (h0 : ∀ x, F 0 x = x) (R : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E, F t x = 0 → ‖x‖ ≤ R) :
    ∃ x : E, F 1 x = 0 := by
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFunL
  let τ : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hτ : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hτmem (t : ℝ) : τ t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let Φ : (Fin (n+1) → ℝ) → (Fin n → ℝ) :=
    fun z => e (F (τ (z 0)) (e.symm (Fin.tail z)))
  have hΦ : Continuous Φ := by
    apply e.continuous.comp
    exact hF.comp_continuous
      ((hτ.comp (continuous_apply 0)).prodMk (e.symm.continuous.comp continuous_tail))
      (fun z => ⟨hτmem (z 0), mem_univ _⟩)
  have hΦ0 (x : Fin n → ℝ) : Φ (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 x) = x := by
    simp [Φ, τ, h0]
  have hΦbound (z : Fin (n+1) → ℝ) (_hz : z 0 ∈ Icc (0 : ℝ) 1) (he : Φ z = 0) :
      ‖Fin.tail z‖ ≤ ‖e.toContinuousLinearMap‖ * R := by
    have he' : F (τ (z 0)) (e.symm (Fin.tail z)) = 0 := by
      apply e.injective
      simpa only [map_zero] using he
    have hb := hbound (τ (z 0)) (hτmem (z 0)) (e.symm (Fin.tail z)) he'
    calc
      ‖Fin.tail z‖ = ‖e (e.symm (Fin.tail z))‖ := by rw [e.apply_symm_apply]
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm (Fin.tail z)‖ :=
        e.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.toContinuousLinearMap‖ * R := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  obtain ⟨x, hx⟩ := exists_zero_of_homotopy_id Φ hΦ hΦ0 _ hΦbound
  refine ⟨e.symm x, ?_⟩
  have h := congrArg e.symm hx
  simpa [Φ, τ] using h

/-- A bounded union of homotopy zeros suffices for continuation. -/
theorem exists_zero_of_bounded_homotopy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ℝ → E → E)
    (hF : ContinuousOn (fun z : ℝ × E => F z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ univ))
    (h0 : ∀ x, F 0 x = x)
    (hbounded : Bornology.IsBounded {x : E | ∃ t ∈ Icc (0 : ℝ) 1, F t x = 0}) :
    ∃ x : E, F 1 x = 0 := by
  obtain ⟨R, hR⟩ := hbounded.exists_norm_le
  exact exists_zero_of_continuous_homotopy F hF h0 R
    (fun t ht x hx => hR x ⟨t, ht, hx⟩)

end Submission.Obl.Root.BoxHomotopy
