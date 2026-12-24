import Lemmas.F4Projector
namespace F4InstantonComplex
private theorem wedge_expand (v : V) (w : Form 2) : wedge1 v w = ∑ i : Fin 26, v i • wedge1 (eVec i) w := by
  ext p
  let ev : Form 3 →ₗ[ℝ] ℝ := (LinearMap.proj p).comp (EuclideanSpace.equiv (IncTuple 3) ℝ).toLinearMap
  change ev (wedge1 v w) = ev (∑ i, v i • wedge1 (eVec i) w)
  rw [map_sum]; simp only [map_smul,smul_eq_mul]
  have eval (u : V) : ev (wedge1 u w) = ∑ j : Fin 3, (-1 : ℝ)^j.val * u (p.val j) * w ⟨p.val ∘ j.succAbove,p.property.comp (Fin.strictMono_succAbove j)⟩ := rfl
  simp only [eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (p.val j)]
  · simp [eVec]; ring
  · intro l _ hl; simp [eVec,Ne.symm hl]
  · simp
private theorem f2_energy (z : Form 2) : inner ℝ (frame2 z) z = (12 : ℝ) * ‖f4Subspace.orthogonalProjectionOnto z‖^2 := (by
  rw [frame_two, LinearMap.smul_apply, real_inner_smul_left]
  apply congrArg (fun a : ℝ => (12 : ℝ) * a)
  let p := f4Subspace.orthogonalProjectionOnto z
  have h := f4Subspace.starProjection_inner_eq_zero z p p.property
  change inner ℝ (z - (p : Form 2)) (p : Form 2) = 0 at h
  rw [inner_sub_left, sub_eq_zero, real_inner_comm] at h
  exact h.trans (real_inner_self_eq_norm_sq (p : Form 2))
  )
theorem frame3_range : LinearMap.range frame3 = W3 := (by
  classical
  let E : Fin 26 → Form 2 →ₗ[ℝ] Form 3 := fun i => wedge1 (k := 2) (eVec i)
  have form (x : Form 3) : frame3 x = ∑ i, E i (frame2 (LinearMap.adjoint (E i) x)) := by
    simp only [frame3, LinearMap.sum_apply, LinearMap.comp_apply, E]
  have energy (x : Form 3) (hx : x ∈ (LinearMap.range frame3)ᗮ) :
      ∀ i, f4Subspace.orthogonalProjectionOnto (LinearMap.adjoint (E i) x) = 0 := by
    as_aux_lemma =>
      let p (i : Fin 26) := f4Subspace.orthogonalProjectionOnto (LinearMap.adjoint (E i) x)
      have hz : inner ℝ (frame3 x) x = 0 :=
        ((LinearMap.range frame3).mem_orthogonal x).mp hx _ (LinearMap.mem_range_self frame3 x)
      have he : ∑ i, (12 : ℝ) * ‖p i‖ ^ 2 = 0 := by
        rw [form, sum_inner] at hz
        refine Eq.trans (Finset.sum_congr rfl ?_) hz
        intro i _
        rw [← LinearMap.adjoint_inner_right, f2_energy]
      have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin 26))) => show 0 ≤ (12 : ℝ) * ‖p i‖ ^ 2 by positivity)).mp he
      intro i
      change p i = 0
      simpa using each i (Finset.mem_univ i)
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [form]
    apply Submodule.sum_mem
    intro i _
    have hm : frame2 (LinearMap.adjoint (E i) x) ∈ f4Subspace := by
      rw [← frame2_range]
      exact LinearMap.mem_range_self _ _
    exact Submodule.subset_span ⟨eVec i, _, hm, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, w, hw, rfl⟩
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range frame3)]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro x hx
    rw [wedge_expand, sum_inner]
    apply Finset.sum_eq_zero
    intro i _
    have ho := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (energy x hx i)
    rw [real_inner_smul_left, ← LinearMap.adjoint_inner_right]
    exact mul_eq_zero_of_right _ (((f4Subspace.mem_orthogonal _).mp ho) w hw)
  )
end F4InstantonComplex
