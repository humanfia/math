import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.GenericTargets

/-!
# Paths of targets avoiding all limiting configurations

One path component of the complement of the exceptional set has full
sphere measure. Work with unnormalized vectors, then normalize each
nonzero coordinate. We move the six entries along segments in the order
01, 02, 12, 03, 13, 23. After the first segment there is always a whole
nondegenerate triangle held fixed.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open NormedSpace Filter Set Topology MeasureTheory Function
open Submission.Lib.TetrahedronIntegral

noncomputable section

abbrev Ambient := Fin 6 → E

def freeTargets : Set Ambient :=
  {v | (∀ i, v i ≠ 0) ∧ Injective (fun i ↦ normalize (v i)) ∧ v ∉ triangleLocus}

theorem continuousAt_normalizedTuple {v : Ambient} (hv : ∀ i, v i ≠ 0) :
    ContinuousAt (fun w : Ambient ↦ fun i ↦ normalize (w i)) v := by
  apply continuousAt_pi.mpr
  intro i
  have h : ContinuousAt (fun w : Ambient ↦ w i) v := (continuous_apply i).continuousAt
  exact (h.norm.inv₀ (norm_ne_zero_iff.mpr (hv i))).smul h

private theorem triangleDet_smul (a b c : ℝ) (u v w : E) :
    triangleDet (a • u) (b • v) (c • w) = (a * b * c) * triangleDet u v w := by
  simp only [triangleDet, PiLp.smul_apply, smul_eq_mul]
  ring

theorem normalize_mem_triangleLocus_iff {v : Ambient} (hv : ∀ i, v i ≠ 0) :
    (fun i ↦ normalize (v i)) ∈ triangleLocus ↔ v ∈ triangleLocus := by
  simp [triangleLocus, NormedSpace.normalize, triangleDet_smul, hv]

theorem mem_freeTargets_iff {v : Ambient} : v ∈ freeTargets ↔
    (∀ i, v i ≠ 0) ∧ (fun i ↦ normalize (v i)) ∉ exceptional := by
  constructor
  · rintro ⟨hv, hi, ht⟩
    exact ⟨hv, fun h ↦ h.elim (fun h' ↦ ht ((normalize_mem_triangleLocus_iff hv).mp h')) (· hi)⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, Classical.not_not.mp (fun hn ↦ h (Or.inr hn)),
      fun ht ↦ h (Or.inl ((normalize_mem_triangleLocus_iff hv).mpr ht))⟩

theorem isOpen_freeTargets : IsOpen freeTargets := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  obtain ⟨hn,hh⟩ := mem_freeTargets_iff.mp hv
  have hcoords : ∀ᶠ w : Ambient in 𝓝 v, ∀ i, w i ≠ 0 :=
    eventually_all.mpr fun i ↦ ((continuous_apply i).continuousAt.eventually_ne (hn i))
  have htarget := (continuousAt_normalizedTuple hn).preimage_mem_nhds (isClosed_exceptional.isOpen_compl.mem_nhds hh)
  filter_upwards [hcoords, htarget] with w hw₁ hw₂ using mem_freeTargets_iff.mpr ⟨hw₁,hw₂⟩

private def startTuple : Ambient :=
  ![WithLp.toLp 2 ![1,1,1,1], WithLp.toLp 2 ![1,0,1,0], WithLp.toLp 2 ![1,0,0,2],
    WithLp.toLp 2 ![1,0,0,1], WithLp.toLp 2 ![1,1,0,0], WithLp.toLp 2 ![1,0,2,0]]

private theorem start_real (i : Fin 6) : startTuple i 0 = 1 := by fin_cases i <;> rfl

private theorem start_ne_zero (i : Fin 6) : startTuple i ≠ 0 := by
  intro h
  have hz := congrArg (fun v : E ↦ v 0) h
  simp only [start_real, PiLp.zero_apply, one_ne_zero] at hz

private theorem mem_line_of_normalize_eq {a b : E} (h : normalize a = normalize b) :
    a ∈ ℝ ∙ b := by
  rw [← norm_smul_normalize a, h]
  exact (ℝ ∙ b).smul_mem _ ((ℝ ∙ b).smul_mem _ (Submodule.mem_span_singleton_self b))

private theorem start_free : startTuple ∈ freeTargets := by
  refine ⟨start_ne_zero, ?_, fun h ↦ ?_⟩
  · intro i j he
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (mem_line_of_normalize_eq he)
    have hr' := congrArg (fun u : E ↦ u 0) hr
    simp [PiLp.smul_apply,start_real] at hr'
    subst r
    rw [one_smul] at hr
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [startTuple] at hr
  · have ha := h.1
    norm_num [startTuple, triangleDet] at ha

private def plane (a b : E) := Submodule.span ℝ ({a,b} : Set E)

private theorem ae_avoid_plane (a b : E) : ∀ᵐ u : Sphere ∂sphereMeasure, u.val ∉ plane a b := by
  apply ae_avoid_submodule
  intro h
  change Submodule.span ℝ {a,b} = ⊤ at h
  rw [← Matrix.range_cons_cons_empty a b ![]] at h
  have hd := finrank_le_of_span_eq_top h
  norm_num at hd

/-- When two entries are sampled independently, either can be used as the
second generator of the plane that the other must avoid. -/
private theorem ae_target_avoid_plane (a : E) (ha : a ≠ 0) (i j : Fin 6) (hij : i ≠ j) :
    ∀ᵐ y ∂targetMeasure 6, (y i).val ∉ plane a (y j).val := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij
  let w (y : Fin 6 → Sphere) : Fin 3 → E := ![(y (j.succAbove k)).val, a, (y j).val]
  have hmeas : MeasurableSet {y | LinearIndependent ℝ (w y)} := by
    apply (isOpen_setOfPred_linearIndependent.preimage ?_).measurableSet
    exact continuous_pi fun s ↦ by fin_cases s <;> dsimp [w] <;> fun_prop
  have hi : ∀ᵐ y ∂targetMeasure 6, LinearIndependent ℝ (w y) := by
    apply ae_insert j hmeas
    filter_upwards [ae_avoid_plane a a] with u hu
    have hau : a ∉ ℝ ∙ u.val := by
      rintro hu'
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hu'
      have hn : c ≠ 0 := by rintro rfl; simp_all
      apply hu
      have hmem : a ∈ plane a a := Submodule.subset_span (by simp)
      simpa [← hc,hn,smul_smul] using (plane a a).smul_mem c⁻¹ hmem
    have hpair : LinearIndependent ℝ ![a,u.val] := by
      apply linearIndependent_fin2.mpr
      exact ⟨fun h ↦ (by have hnorm := mem_sphere_zero_iff_norm.mp u.property; change u.val = 0 at h; rw [h] at hnorm; norm_num at hnorm : False),
        fun c hc ↦ hau (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)⟩
    filter_upwards [(Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 5 ↦ sphereMeasure) (i := k)).eventually
      (ae_avoid_plane a u.val)] with v hv
    apply linearIndependent_finSucc.mpr
    simpa [w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, plane, Matrix.range_cons_cons_empty]
      using (show LinearIndependent ℝ ![a,u.val] ∧ (v k).val ∉ plane u.val a from ⟨hpair, by simpa only [plane, Set.pair_comm u.val a] using hv⟩)
  filter_upwards [hi] with y hy
  have hh := (linearIndependent_finSucc.mp hy).2
  simpa [w,plane,Matrix.range_cons_cons_empty,Set.pair_comm (y j).val a] using hh

private def blend (t : ℝ) (a b : E) : E := (1-t) • a + t • b

private theorem joined_update (v : Ambient) (i : Fin 6) (b : E) (hv : v ∈ freeTargets)
    (hb : ∀ j, i ≠ j → b ∉ plane (v i) (v j))
    (htri : ∀ t ∈ Icc (0 : ℝ) 1, update v i (blend t (v i) b) ∉ triangleLocus) :
    JoinedIn freeTargets v (update v i b) := by
  let V (t : unitInterval) := update v i (blend t (v i) b)
  have hstart : V 0 = v := by simp [V,blend]
  refine ⟨⟨⟨V, ?_⟩,hstart,by simp [V,blend]⟩, ?_⟩
  · apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [V,update_self,blend]
      fun_prop
    · simpa [V,update_of_ne h] using (continuous_const : Continuous (fun _ : unitInterval ↦ v j))
  intro t
  by_cases h₀ : t.val = 0
  · simpa [show t = 0 from Subtype.ext h₀,hstart] using hv
  have hc (j : Fin 6) (hj : i ≠ j) : V t i ∉ ℝ ∙ (v j) := by
    intro he
    let P := plane (v i) (v j)
    have hleft : v i ∈ P := Submodule.subset_span (by simp)
    have hsub : ℝ ∙ (v j) ≤ P := Submodule.span_mono (by simp)
    have hmem := hsub he
    simp only [V,update_self,blend] at hmem
    have hm : t.val • b ∈ P := (P.add_mem_iff_right (P.smul_mem _ hleft)).mp hmem
    exact hb j hj (by simpa [smul_smul,h₀] using P.smul_mem t.val⁻¹ hm)
  refine ⟨fun j hj ↦ ?_, ?_, htri t t.property⟩
  · by_cases he : j = i
    · subst j
      obtain ⟨k,hk⟩ := exists_ne i
      change V t i = 0 at hj
      exact hc k hk.symm (hj ▸ Submodule.zero_mem _)
    · exact hv.1 j (by simpa [V,update_of_ne he] using hj)
  · intro j k he
    by_cases hj : j = i
    · subst j
      by_contra hk
      exact hc k hk (mem_line_of_normalize_eq (by simpa [V, update_of_ne (Ne.symm hk)] using he))
    · by_cases hk : k = i
      · subst k
        exact False.elim (hc j (Ne.symm hj) (mem_line_of_normalize_eq
          (by simpa [V, update_of_ne hj] using he.symm)))
      · exact hv.2.1 (by simpa [V,update_of_ne hj,update_of_ne hk] using he)

private def mixed (y : Ambient) (J : Finset (Fin 6)) : Ambient :=
  fun e ↦ if e ∈ J then y e else startTuple e

private theorem joined_mixed_insert (y : Ambient) (J : Finset (Fin 6)) (i : Fin 6) (hi : i ∉ J)
    (hJ : JoinedIn freeTargets startTuple (mixed y J))
    (hstatic : ∀ i j, y i ∉ plane (startTuple i) (startTuple j))
    (hmoving : ∀ i j, i ≠ j → y i ∉ plane (startTuple i) (y j))
    (htri : ∀ t ∈ Icc (0 : ℝ) 1,
      update (mixed y J) i (blend t (mixed y J i) (y i)) ∉ triangleLocus) :
    JoinedIn freeTargets startTuple (mixed y (insert i J)) := by
  have he : mixed y (insert i J) = update (mixed y J) i (y i) := by
    funext k
    by_cases hk : k = i <;> simp [mixed, hk, update_of_ne]
  rw [he]
  apply hJ.trans (joined_update _ i (y i) hJ.target_mem ?_ htri)
  intro j hij
  by_cases hj : j ∈ J
  · simpa [mixed,hi,hj] using hmoving i j hij
  · simpa [mixed,hi,hj] using hstatic i j

private theorem keep_first (v : Ambient) {i : Fin 6} (b : E)
    (hi : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 3) (hn : triangleDet (v 0) (v 1) (v 3) ≠ 0) :
    update v i b ∉ triangleLocus := fun h ↦ hn
  (by simpa only [update_of_ne (Ne.symm hi.1), update_of_ne (Ne.symm hi.2.1),
    update_of_ne (Ne.symm hi.2.2)] using h.1)

private theorem keep_second (v : Ambient) {i : Fin 6} (b : E)
    (hi : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4) (hn : triangleDet (v 0) (v 2) (v 4) ≠ 0) :
    update v i b ∉ triangleLocus := fun h ↦ hn
  (by simpa only [update_of_ne (Ne.symm hi.1), update_of_ne (Ne.symm hi.2.1),
    update_of_ne (Ne.symm hi.2.2)] using h.2)

private theorem joined_six_segments (y : Ambient)
    (hstatic : ∀ i j, y i ∉ plane (startTuple i) (startTuple j))
    (hmoving : ∀ i j, i ≠ j → y i ∉ plane (startTuple i) (y j))
    (hbase : y 0 1 - y 0 2 ≠ 0) (h₂ : y 0 2 ≠ 0) (hA : triangleDet (y 0) (y 1) (y 3) ≠ 0) :
    JoinedIn freeTargets startTuple y := by
  have w₀ : JoinedIn freeTargets startTuple (mixed y ∅) := by
    rw [show mixed y ∅ = startTuple from funext fun i ↦ by simp [mixed]]
    exact JoinedIn.refl start_free
  have w₁ := joined_mixed_insert y ∅ 0 (by decide) w₀ hstatic hmoving (by
    intro t ht h
    have ha := h.1
    have hb := h.2
    norm_num [mixed,startTuple,triangleDet,blend,update_of_ne, PiLp.add_apply,PiLp.smul_apply] at ha hb
    by_cases hzero : t = 0
    · simp [hzero] at ha
    · apply hbase
      apply (mul_eq_zero.mp (show t * (y 0 1 - y 0 2) = 0 by linarith)).resolve_left hzero)
  have w₂ := joined_mixed_insert y _ 1 (by decide) w₁ hstatic hmoving (by
    intro t _
    apply keep_second _ _ (by decide)
    norm_num [mixed,triangleDet,startTuple]
    exact h₂)
  have w₃ := joined_mixed_insert y _ 3 (by decide) w₂ hstatic hmoving (by
    intro t _
    apply keep_second _ _ (by decide)
    norm_num [mixed,triangleDet,startTuple]
    exact h₂)
  have w₄ := joined_mixed_insert y _ 2 (by decide) w₃ hstatic hmoving (by
    intro t _
    exact keep_first _ _ (by decide) (by simpa [mixed] using hA))
  have w₅ := joined_mixed_insert y _ 4 (by decide) w₄ hstatic hmoving (by
    intro t _
    exact keep_first _ _ (by decide) (by simpa [mixed] using hA))
  have w₆ := joined_mixed_insert y _ 5 (by decide) w₅ hstatic hmoving (by
    intro t _
    exact keep_first _ _ (by decide) (by simpa [mixed] using hA))
  have he : insert 5 (insert 4 (insert 2 (insert 3 (insert 1 (insert 0 ∅))))) =
      (Finset.univ : Finset (Fin 6)) := by decide
  rwa [he,show mixed y Finset.univ = y from funext fun i ↦ by simp [mixed]] at w₆

/-- A single component contains the six unit vectors of almost every target.
The base entry is changed first and the two triangle determinants protect
the subsequent edge changes in turn. -/
theorem ae_joined_freeTargets :
    ∃ a : Ambient, a ∈ freeTargets ∧
      ∀ᵐ y ∂targetMeasure 6, JoinedIn freeTargets a (fun i ↦ (y i).val) := by
  refine ⟨startTuple,start_free,?_⟩
  have hs (i j : Fin 6) : ∀ᵐ y ∂targetMeasure 6, (y i).val ∉ plane (startTuple i) (startTuple j) :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 6 ↦ sphereMeasure) (i := i)).eventually (ae_avoid_plane _ _)
  have hm (i j : Fin 6) : ∀ᵐ y ∂targetMeasure 6, i ≠ j → (y i).val ∉ plane (startTuple i) (y j).val :=
    if h : i ≠ j then (ae_target_avoid_plane _ (start_ne_zero i) i j h).mono fun _ hh _ ↦ hh
    else .of_forall (by simp [h])
  let c (i : Fin 4) := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  have hc₁ := ae_coordForm (c 1 - c 2) (x := WithLp.toLp 2 ![0,1,0,0]) (by norm_num [c])
  have hc₂ := ae_coordForm (c 2) (x := WithLp.toLp 2 ![0,0,1,0]) (by norm_num [c])
  have h₀ := Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 6 ↦ sphereMeasure) (i := 0)
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (hs i)),
    eventually_all.mpr (fun i ↦ eventually_all.mpr (hm i)), h₀.eventually hc₁,
    h₀.eventually hc₂, ae_triangleDet_ne_zero] with y h₁ h₂ h₃ h₄ h₅
  exact joined_six_segments _ h₁ h₂ h₃ h₄ h₅

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
