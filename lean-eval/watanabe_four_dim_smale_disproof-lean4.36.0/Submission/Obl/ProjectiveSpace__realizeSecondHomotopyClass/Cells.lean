import Mathlib

/-! The disk characteristic map for complex projective space. -/

namespace Submission.Obl.ProjectiveSpace__realizeSecondHomotopyClass

open Set Metric Topology Function
open scoped LinearAlgebra.Projectivization
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Distinct lines form an open set of pairs, as linear independence is open. -/
theorem projective_t2 : T2Space (ℙ ℂ E) := by
  let q := Projectivization.mk' ℂ (V := E)
  have hq : IsOpenQuotientMap q := Projectivization.isOpenQuotientMap_mk'
  apply t2_iff_isClosed_diagonal.mpr
  apply isOpen_compl_iff.mp
  apply (hq.prodMap hq).isQuotientMap.isOpen_preimage.mp
  let pair (z : {v : E // v ≠ 0} × {v : E // v ≠ 0}) : Fin 2 → E :=
    ![z.2.val, z.1.val]
  have hp : Continuous pair := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_subtype_val.comp continuous_fst
  convert (isOpen_setOfPred_linearIndependent (𝕜 := ℂ)).preimage hp using 1
  ext z
  change (Projectivization.mk ℂ z.1.val z.1.prop ≠ Projectivization.mk ℂ z.2.val z.2.prop) ↔
    LinearIndependent ℂ ![z.2.val, z.1.val]
  rw [ne_eq, Projectivization.mk_eq_mk_iff', LinearIndependent.pair_iff' z.2.prop]
  simp

/-- The attaching map sends a unit vector to its complex line. -/
def sphereProject (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    C(sphere (0 : E) 1, ℙ ℂ E) :=
  ⟨fun x ↦ Projectivization.mk ℂ x.val (ne_of_mem_sphere x.prop one_ne_zero),
    Projectivization.continuous_mk continuous_subtype_val _⟩

theorem sphereProject_surjective : Surjective (sphereProject E) := by
  apply Projectivization.ind
  intro v hv
  let r := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  let u : sphere (0 : E) 1 := ⟨(r : ℂ) • v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv))⟩
  exact ⟨u, (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(r : ℂ), rfl⟩⟩

/-- Inclusion of the projective hyperplane with first coordinate zero. -/
def includeLine (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    C(ℙ ℂ E, ℙ ℂ (ℂ × E)) :=
  ⟨Projectivization.map (LinearMap.inr ℂ ℂ E) LinearMap.inr_injective,
    Projectivization.continuous_map _ (ContinuousLinearMap.inr ℂ ℂ E).continuous⟩

theorem includeLine_injective : Injective (includeLine E) :=
  Projectivization.map_injective _ LinearMap.inr_injective

private def diskVector (x : closedBall (0 : E) 1) : ℂ × E :=
  ((1 - ‖x.val‖ : ℝ), x.val)

omit [NormedSpace ℂ E] in
private theorem diskVector_ne_zero (x : closedBall (0 : E) 1) : diskVector x ≠ 0 := by
  intro h
  have hx : x.val = 0 := congrArg Prod.snd h
  have h0 : ((1 - ‖x.val‖ : ℝ) : ℂ) = 0 := congrArg Prod.fst h
  simp [hx] at h0

/-- On the interior, the nonzero real first coordinate fixes the complex phase. -/
def projectiveCell (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    C(closedBall (0 : E) 1, ℙ ℂ (ℂ × E)) :=
  ⟨fun x ↦ Projectivization.mk ℂ (diskVector x) (diskVector_ne_zero x),
    Projectivization.continuous_mk (by unfold diskVector; fun_prop) _⟩

theorem projectiveCell_boundary (u : sphere (0 : E) 1) :
    projectiveCell E ⟨u.val, sphere_subset_closedBall u.prop⟩ =
      includeLine E (sphereProject E u) := by
  change Projectivization.mk ℂ _ _ = Projectivization.map _ LinearMap.inr_injective (Projectivization.mk _ _ _)
  rw [Projectivization.map_mk]
  congr 1
  exact Prod.ext (by simp [diskVector, mem_sphere_zero_iff_norm.mp u.prop]) rfl

private theorem affine_in_cell (w : E) :
    Projectivization.mk ℂ ((1 : ℂ), w) (fun h ↦ one_ne_zero (congrArg Prod.fst h)) ∈
      range (projectiveCell E) := by
  let r : ℝ := (1 + ‖w‖)⁻¹
  have hd : (0 : ℝ) < 1 + ‖w‖ := by positivity
  have hr : 0 < r := inv_pos.mpr hd
  have he : r * (1 + ‖w‖) = 1 := inv_mul_cancel₀ hd.ne'
  have hn : ‖(r : ℂ) • w‖ = r * ‖w‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  let x : closedBall (0 : E) 1 := ⟨(r : ℂ) • w, mem_closedBall_zero_iff.mpr (by
    rw [hn]; linarith [mul_add r 1 ‖w‖])⟩
  refine ⟨x, (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(r : ℂ), Prod.ext ?_ rfl⟩⟩
  change (r : ℂ) * 1 = ((1 - ‖(r : ℂ) • w‖ : ℝ) : ℂ)
  rw [mul_one, hn, Complex.ofReal_inj]
  linarith [mul_add r 1 ‖w‖]

theorem projectiveCell_surjective : Surjective (projectiveCell E) := by
  apply Projectivization.ind
  rintro ⟨a, w⟩ h
  by_cases ha : a = 0
  · subst a
    have hw : w ≠ 0 := fun e ↦ h (Prod.ext rfl e)
    obtain ⟨u, hu⟩ := sphereProject_surjective (Projectivization.mk ℂ w hw)
    refine ⟨⟨u.val, sphere_subset_closedBall u.prop⟩, (projectiveCell_boundary u).trans ?_⟩
    rw [hu]
    exact Projectivization.map_mk _ LinearMap.inr_injective _ _
  · obtain ⟨x, hx⟩ := affine_in_cell (a⁻¹ • w)
    exact ⟨x, hx.trans ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨a⁻¹, Prod.ext (inv_mul_cancel₀ ha) rfl⟩)⟩

theorem projectiveCell_quotient [FiniteDimensional ℂ E] : IsQuotientMap (projectiveCell E) := by
  let : T2Space (ℙ ℂ (ℂ × E)) := projective_t2
  exact (projectiveCell E).continuous.isClosedMap.isQuotientMap
    (projectiveCell E).continuous projectiveCell_surjective

/-- Only boundary points can be identified by the characteristic map. -/
theorem projectiveCell_fibers {x y : closedBall (0 : E) 1}
    (h : projectiveCell E x = projectiveCell E y) :
    x = y ∨ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have h₁ : c * ((1 - ‖y.val‖ : ℝ) : ℂ) = ((1 - ‖x.val‖ : ℝ) : ℂ) := congrArg Prod.fst hc
  have h₂ : c • y.val = x.val := congrArg Prod.snd hc
  have hn₁ := congrArg norm h₁
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (sub_nonneg.mpr (mem_closedBall_zero_iff.mp y.prop)), Real.norm_of_nonneg
    (sub_nonneg.mpr (mem_closedBall_zero_iff.mp x.prop))] at hn₁
  have hn₂ := congrArg norm h₂
  rw [norm_smul] at hn₂
  have hc1 : ‖c‖ = 1 := by linarith [mul_sub ‖c‖ 1 ‖y.val‖]
  rw [hc1, one_mul] at hn₂
  by_cases hy : ‖y.val‖ = 1
  · exact Or.inr ⟨hn₂ ▸ hy, hy⟩
  · have hd : ((1 - ‖y.val‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hy))
    rw [← hn₂] at h₁
    have : c = 1 := (mul_left_inj' hd).mp (h₁.trans (one_mul _).symm)
    simp [this] at h₂
    exact Or.inl (Subtype.ext h₂.symm)

/-- Glue a map on the hyperplane to a map on the characteristic disk along their
common boundary values. Both restrictions are equalities of continuous maps. -/
theorem glue_projectiveCell [FiniteDimensional ℂ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(ℙ ℂ E, Y)) (g : C(closedBall (0 : E) 1, Y))
    (agree : ∀ u : sphere (0 : E) 1, g ⟨u.val, sphere_subset_closedBall u.prop⟩ =
      f (sphereProject E u)) :
    ∃ F : C(ℙ ℂ (ℂ × E), Y), F.comp (projectiveCell E) = g ∧ F.comp (includeLine E) = f := by
  have fac : FactorsThrough g (projectiveCell E) := by
    intro x y h
    rcases projectiveCell_fibers h with rfl | ⟨hx,hy⟩
    · rfl
    · let a : sphere (0 : E) 1 := ⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩
      let b : sphere (0 : E) 1 := ⟨y.val, mem_sphere_zero_iff_norm.mpr hy⟩
      have hab : sphereProject E a = sphereProject E b := includeLine_injective
        ((projectiveCell_boundary a).symm.trans (h.trans (projectiveCell_boundary b)))
      exact (agree a).trans ((congrArg f hab).trans (agree b).symm)
  let F := projectiveCell_quotient.lift g fac
  have hF : F.comp (projectiveCell E) = g := projectiveCell_quotient.lift_comp g fac
  refine ⟨F, hF, ContinuousMap.ext fun x ↦ ?_⟩
  obtain ⟨u, rfl⟩ := sphereProject_surjective x
  change F (includeLine E (sphereProject E u)) = f (sphereProject E u)
  rw [← projectiveCell_boundary]
  exact (DFunLike.congr_fun hF _).trans (agree u)

end
end Submission.Obl.ProjectiveSpace__realizeSecondHomotopyClass
