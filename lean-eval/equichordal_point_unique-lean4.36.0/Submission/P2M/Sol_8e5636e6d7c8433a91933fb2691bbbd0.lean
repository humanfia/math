import Submission.P2M.Context_d666e2dd3f0d4c4b83338204e09c2b65
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveAffineCharts
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
                                                                  
                                              
                                                

open Topology Filter Metric Set
open scoped Manifold ContDiff

namespace Geometry.Equichordal

private theorem unitComplex_action_continuous (n : ℕ) :
    Continuous fun p : UnitComplex × UnitVector n => p.1 • p.2 := by
  apply Continuous.subtype_mk
  fun_prop

private theorem projectiveAffineInsert_ne_zero (n : ℕ) (i : Fin (n+1))
    (z : Fin n → ℂ) : projectiveAffineInsert n i z ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [projectiveAffineInsert] at hi
private theorem unitComplex_coe_ne_zero (u : UnitComplex) :
    ((u.1 : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero u.1
private noncomputable def projectiveAffineCoordinate
    (n : ℕ) (i : Fin (n+1)) : CP n → (Fin n → ℂ) :=
  Quotient.lift (projectiveAffineRawCoordinate n i) (by
    intro v w hvw
    change (unitComplexOrbitRel n).r v w at hvw
    rw [unitComplexOrbitRel, MulAction.orbitRel_apply,
      MulAction.mem_orbit_iff] at hvw
    obtain ⟨u, hu⟩ := hvw
    funext j
    have hval := congrArg Subtype.val hu
    have hj := congrFun hval (i.succAbove j)
    have hi := congrFun hval i
    change ((u.1 : ℂˣ) : ℂ) * w.1 (i.succAbove j) =
      v.1 (i.succAbove j) at hj
    change ((u.1 : ℂˣ) : ℂ) * w.1 i = v.1 i at hi
    rw [projectiveAffineRawCoordinate, projectiveAffineRawCoordinate,
      ← hj, ← hi]
    field_simp [unitComplex_coe_ne_zero u])
@[simp] private theorem projectiveAffineCoordinate_mk
    (n : ℕ) (i : Fin (n+1)) (v : UnitVector n) :
    projectiveAffineCoordinate n i
        (Quotient.mk (unitComplexOrbitRel n) v) =
      projectiveAffineRawCoordinate n i v := rfl
private theorem mem_projectiveAffineSource_mk_iff
    (n : ℕ) (i : Fin (n+1)) (v : UnitVector n) :
    Quotient.mk (unitComplexOrbitRel n) v ∈ projectiveAffineSource n i ↔
      v.1 i ≠ 0 := by
  constructor
  · intro h
    exact h v rfl
  · intro hv w hw
    have hrel : (unitComplexOrbitRel n).r w v := Quotient.eq.mp hw
    rw [unitComplexOrbitRel, MulAction.orbitRel_apply,
      MulAction.mem_orbit_iff] at hrel
    obtain ⟨u, hu⟩ := hrel
    have hval := congrArg Subtype.val hu
    have hi := congrFun hval i
    change ((u.1 : ℂˣ) : ℂ) * v.1 i = w.1 i at hi
    rw [← hi]
    exact mul_ne_zero (unitComplex_coe_ne_zero u) hv
private theorem unitVector_ne_zero (n : ℕ) (v : UnitVector n) : v.1 ≠ 0 := by
  intro hv
  have := v.2
  simp [hv] at this
private theorem unitVector_exists_coordinate_ne_zero
    (n : ℕ) (v : UnitVector n) : ∃ i, v.1 i ≠ 0 := by
  by_contra h
  push Not at h
  apply unitVector_ne_zero n v
  apply _root_.funext
  intro i
  exact h i
private theorem projectivize_smul_unitVector
    (n : ℕ) (a : ℂ) (ha : a ≠ 0) (v : UnitVector n) :
    projectivizeVector n (a • v.1)
        (smul_ne_zero ha (unitVector_ne_zero n v)) =
      Quotient.mk (unitComplexOrbitRel n) v := by
  apply Quotient.sound
  change (unitComplexOrbitRel n).r
    (unitNormalize n (a • v.1)
      (smul_ne_zero ha (unitVector_ne_zero n v))) v
  rw [unitComplexOrbitRel, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  let c : ℂ := (‖a • v.1‖ : ℂ)⁻¹ * a
  have hnorma : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnormc : ‖c‖ = 1 := by
    rw [show ‖c‖ = ‖(‖a • v.1‖ : ℂ)⁻¹‖ * ‖a‖ by
      simp [c]]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      norm_smul, v.2, mul_one]
    exact inv_mul_cancel₀ hnorma
  have hc : c ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [hnormc]
    exact one_ne_zero
  let u : UnitComplex := ⟨Units.mk0 c hc, by
    change ‖c‖ = 1
    exact hnormc⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext
  change c • v.1 = (‖a • v.1‖ : ℂ)⁻¹ • (a • v.1)
  rw [← mul_smul]
private theorem projectiveAffineInsert_rawCoordinate_eq_smul
    (n : ℕ) (i : Fin (n+1)) (v : UnitVector n) (hv : v.1 i ≠ 0) :
    projectiveAffineInsert n i (projectiveAffineRawCoordinate n i v) =
      (v.1 i)⁻¹ • v.1 := by
  apply _root_.funext
  apply (Fin.forall_iff_succAbove
    (P := fun k => projectiveAffineInsert n i
      (projectiveAffineRawCoordinate n i v) k = ((v.1 i)⁻¹ • v.1) k) i).2
  constructor
  · simp [projectiveAffineInsert, hv]
  · intro j
    simp [projectiveAffineInsert, projectiveAffineRawCoordinate, div_eq_inv_mul]
private theorem projectiveAffineCoordinate_projectivize_insert
    (n : ℕ) (i : Fin (n+1)) (z : Fin n → ℂ) :
      projectiveAffineCoordinate n i
        (projectivizeVector n (projectiveAffineInsert n i z)
          (projectiveAffineInsert_ne_zero n i z)) = z := by
  change projectiveAffineRawCoordinate n i
    (unitNormalize n (projectiveAffineInsert n i z)
      (projectiveAffineInsert_ne_zero n i z)) = z
  funext j
  simp only [projectiveAffineRawCoordinate, unitNormalize, projectiveAffineInsert,
    Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
    Pi.smul_apply, smul_eq_mul]
  have hn : ‖projectiveAffineInsert n i z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (projectiveAffineInsert_ne_zero n i z)
  have hnc : (‖projectiveAffineInsert n i z‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hn
  change (‖(@Fin.insertNth n (fun _ => ℂ) i 1 z)‖ : ℂ) ≠ 0 at hnc
  field_simp [hnc]
private theorem projectivize_insert_affineCoordinate_mk
    (n : ℕ) (i : Fin (n+1)) (v : UnitVector n) (hv : v.1 i ≠ 0) :
    projectivizeVector n
        (projectiveAffineInsert n i
          (projectiveAffineCoordinate n i
            (Quotient.mk (unitComplexOrbitRel n) v)))
        (projectiveAffineInsert_ne_zero n i _) =
      Quotient.mk (unitComplexOrbitRel n) v := by
  rw [projectiveAffineCoordinate_mk]
  simpa only [projectiveAffineInsert_rawCoordinate_eq_smul n i v hv] using
    projectivize_smul_unitVector n (v.1 i)⁻¹ (inv_ne_zero hv) v
private theorem projectivize_insert_mem_affineSource
    (n : ℕ) (i : Fin (n+1)) (z : Fin n → ℂ) :
    projectivizeVector n (projectiveAffineInsert n i z)
        (projectiveAffineInsert_ne_zero n i z) ∈
      projectiveAffineSource n i := by
  change Quotient.mk (unitComplexOrbitRel n)
    (unitNormalize n (projectiveAffineInsert n i z)
      (projectiveAffineInsert_ne_zero n i z)) ∈ projectiveAffineSource n i
  apply (mem_projectiveAffineSource_mk_iff n i _).2
  simp only [unitNormalize, projectiveAffineInsert,
    Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero <| Complex.ofReal_ne_zero.mpr <|
    norm_ne_zero_iff.mpr (projectiveAffineInsert_ne_zero n i z)) one_ne_zero
private theorem isOpen_projectiveAffineSource
    (n : ℕ) (i : Fin (n+1)) : IsOpen (projectiveAffineSource n i) := by
  let _ : ContinuousSMul UnitComplex (UnitVector n) :=
    ⟨unitComplex_action_continuous n⟩
  apply (MulAction.isOpenQuotientMap_quotientMk.isQuotientMap.isOpen_preimage).mp
  have hpre : (Quotient.mk (unitComplexOrbitRel n)) ⁻¹'
      projectiveAffineSource n i = {v : UnitVector n | v.1 i ≠ 0} := by
    ext v
    exact mem_projectiveAffineSource_mk_iff n i v
  change IsOpen ((Quotient.mk (unitComplexOrbitRel n)) ⁻¹'
    projectiveAffineSource n i)
  rw [hpre]
  exact (isClosed_singleton.preimage <|
    (continuous_apply i).comp continuous_subtype_val).isOpen_compl
private theorem projectiveAffineRawCoordinate_continuousOn
    (n : ℕ) (i : Fin (n+1)) :
    ContinuousOn (projectiveAffineRawCoordinate n i)
      {v : UnitVector n | v.1 i ≠ 0} := by
  intro v hv
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi'
  intro j
  exact (((continuous_apply (i.succAbove j)).comp
    continuous_subtype_val).continuousAt.div
      ((continuous_apply i).comp continuous_subtype_val).continuousAt hv)
private theorem projectiveAffineCoordinate_continuousOn
    (n : ℕ) (i : Fin (n+1)) :
    ContinuousOn (projectiveAffineCoordinate n i)
      (projectiveAffineSource n i) := by
  let _ : ContinuousSMul UnitComplex (UnitVector n) :=
    ⟨unitComplex_action_continuous n⟩
  let q : UnitVector n → CP n := Quotient.mk (unitComplexOrbitRel n)
  have hq : IsOpenQuotientMap q :=
    MulAction.isOpenQuotientMap_quotientMk
  apply (hq.isQuotientMap.continuousOn_isOpen_iff
    (isOpen_projectiveAffineSource n i)).2
  have hpre : (Quotient.mk (unitComplexOrbitRel n)) ⁻¹'
      projectiveAffineSource n i = {v : UnitVector n | v.1 i ≠ 0} := by
    ext v
    exact mem_projectiveAffineSource_mk_iff n i v
  change ContinuousOn (projectiveAffineRawCoordinate n i)
    ((Quotient.mk (unitComplexOrbitRel n)) ⁻¹'
      projectiveAffineSource n i)
  rw [hpre]
  exact projectiveAffineRawCoordinate_continuousOn n i
private theorem projectiveAffineInsert_continuous
    (n : ℕ) (i : Fin (n+1)) : Continuous (projectiveAffineInsert n i) := by
  apply continuous_pi
  intro k
  by_cases hk : k = i
  · subst k
    simpa [projectiveAffineInsert] using
      (continuous_const : Continuous fun _ : Fin n → ℂ => (1 : ℂ))
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simpa [projectiveAffineInsert] using (continuous_apply j)
private theorem projectivizeAffineInsert_continuous
    (n : ℕ) (i : Fin (n+1)) :
    Continuous fun z : Fin n → ℂ =>
      projectivizeVector n (projectiveAffineInsert n i z)
        (projectiveAffineInsert_ne_zero n i z) := by
  have hins := projectiveAffineInsert_continuous n i
  have hnorm : Continuous fun z : Fin n → ℂ =>
      (‖projectiveAffineInsert n i z‖ : ℂ) :=
    by fun_prop
  have hnorm_ne : ∀ z : Fin n → ℂ,
      (‖projectiveAffineInsert n i z‖ : ℂ) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.mpr <|
      norm_ne_zero_iff.mpr (projectiveAffineInsert_ne_zero n i z)
  have hinv : Continuous fun z : Fin n → ℂ =>
      (‖projectiveAffineInsert n i z‖ : ℂ)⁻¹ := hnorm.inv₀ hnorm_ne
  have hnormalized : Continuous fun z : Fin n → ℂ =>
      (‖projectiveAffineInsert n i z‖ : ℂ)⁻¹ •
        projectiveAffineInsert n i z := hinv.smul hins
  have hunit : Continuous fun z : Fin n → ℂ =>
      unitNormalize n (projectiveAffineInsert n i z)
        (projectiveAffineInsert_ne_zero n i z) := by
    apply Continuous.subtype_mk hnormalized
  exact continuous_quot_mk.comp hunit
private theorem affineChart_exists (n : ℕ) (i : Fin (n+1)) :
    ∃ e : OpenPartialHomeomorph (CP n) (Fin n → ℂ),
      ProjectiveAffineChartCharacterization n i e := by
  let invFun : (Fin n → ℂ) → CP n := fun z =>
    projectivizeVector n (projectiveAffineInsert n i z)
      (projectiveAffineInsert_ne_zero n i z)
  let e : PartialEquiv (CP n) (Fin n → ℂ) :=
    { toFun := projectiveAffineCoordinate n i
      invFun := invFun
      source := projectiveAffineSource n i
      target := Set.univ
      map_source' := by simp
      map_target' := by
        intro z _
        exact projectivize_insert_mem_affineSource n i z
      left_inv' := by
        intro p hp
        induction p using Quotient.inductionOn with
        | _ v =>
            exact projectivize_insert_affineCoordinate_mk n i v
              ((mem_projectiveAffineSource_mk_iff n i v).mp hp)
      right_inv' := by
        intro z _
        exact projectiveAffineCoordinate_projectivize_insert n i z }
  let h : PartialHomeomorph (CP n) (Fin n → ℂ) :=
    { toPartialEquiv := e
      continuousOn_toFun := projectiveAffineCoordinate_continuousOn n i
      continuousOn_invFun :=
        (projectivizeAffineInsert_continuous n i).continuousOn }
  let E : OpenPartialHomeomorph (CP n) (Fin n → ℂ) :=
    { toPartialHomeomorph := h
      open_source := isOpen_projectiveAffineSource n i
      open_target := isOpen_univ }
  refine ⟨E, ?_⟩
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro v _
    rfl
  · intro z
    rfl
private noncomputable def affineChart (n : ℕ) (i : Fin (n+1)) :
    OpenPartialHomeomorph (CP n) (Fin n → ℂ) :=
  Classical.choose (affineChart_exists n i)
private theorem affineChart_characterization (n : ℕ) (i : Fin (n+1)) :
    ProjectiveAffineChartCharacterization n i (affineChart n i) :=
  Classical.choose_spec (affineChart_exists n i)
private def affineOverlap (n : ℕ) (i j : Fin (n+1)) : Set (Fin n → ℂ) :=
  {z | projectivizeVector n (projectiveAffineInsert n i z)
    (projectiveAffineInsert_ne_zero n i z) ∈ (affineChart n j).source}
private noncomputable def affineTransition (n : ℕ) (i j : Fin (n+1)) :
    (Fin n → ℂ) → (Fin n → ℂ) :=
  fun z => affineChart n j
    (projectivizeVector n (projectiveAffineInsert n i z)
      (projectiveAffineInsert_ne_zero n i z))
private theorem mem_affineOverlap_iff
    (n : ℕ) (i j : Fin (n+1)) (z : Fin n → ℂ) :
    z ∈ affineOverlap n i j ↔ projectiveAffineInsert n i z j ≠ 0 := by
  rw [affineOverlap, (affineChart_characterization n j).1]
  change Quotient.mk (unitComplexOrbitRel n)
      (unitNormalize n (projectiveAffineInsert n i z)
        (projectiveAffineInsert_ne_zero n i z)) ∈
      projectiveAffineSource n j ↔ _
  rw [mem_projectiveAffineSource_mk_iff]
  simp only [unitNormalize, Pi.smul_apply, smul_eq_mul]
  have hn : (‖projectiveAffineInsert n i z‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr <|
      norm_ne_zero_iff.mpr (projectiveAffineInsert_ne_zero n i z)
  simp [hn]
private theorem isOpen_affineOverlap
    (n : ℕ) (i j : Fin (n+1)) : IsOpen (affineOverlap n i j) := by
  unfold affineOverlap
  exact (affineChart n j).open_source.preimage
    (projectivizeAffineInsert_continuous n i)
private theorem affineTransition_eq_rational_on
    (n : ℕ) (i j : Fin (n+1)) :
    Set.EqOn (affineTransition n i j)
      (fun z k => projectiveAffineInsert n i z (j.succAbove k) /
        projectiveAffineInsert n i z j)
      (affineOverlap n i j) := by
  intro z hz
  let v := unitNormalize n (projectiveAffineInsert n i z)
    (projectiveAffineInsert_ne_zero n i z)
  have hvsource : Quotient.mk (unitComplexOrbitRel n) v ∈
      (affineChart n j).source := hz
  have hchart := (affineChart_characterization n j).2.2.1 v hvsource
  change affineTransition n i j z = _
  rw [affineTransition]
  change affineChart n j (Quotient.mk (unitComplexOrbitRel n) v) = _
  rw [hchart]
  funext k
  simp only [projectiveAffineRawCoordinate, v, unitNormalize,
    Pi.smul_apply, smul_eq_mul]
  have hn : (‖projectiveAffineInsert n i z‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr <|
      norm_ne_zero_iff.mpr (projectiveAffineInsert_ne_zero n i z)
  field_simp [hn]
private theorem projectiveAffineInsert_coordinate_analyticAt
    (n : ℕ) (i k : Fin (n+1)) (z : Fin n → ℂ) :
    AnalyticAt ℂ (fun w => projectiveAffineInsert n i w k) z := by
  by_cases hk : k = i
  · subst k
    simpa [projectiveAffineInsert] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : Fin n → ℂ => (1 : ℂ)) z)
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
    simp only [projectiveAffineInsert, Fin.insertNth_apply_succAbove]
    change AnalyticAt ℂ (ContinuousLinearMap.proj (R := ℂ) l) z
    exact (ContinuousLinearMap.proj (R := ℂ) l).analyticAt z
private theorem affineChart_transition_analytic
    (n : ℕ) (i j : Fin (n+1)) :
  AnalyticOnNhd ℂ (affineTransition n i j) (affineOverlap n i j) := by
  let g : (Fin n → ℂ) → (Fin n → ℂ) := fun z k =>
    projectiveAffineInsert n i z (j.succAbove k) /
      projectiveAffineInsert n i z j
  have hg : AnalyticOnNhd ℂ g (affineOverlap n i j) := by
    intro z hz
    apply AnalyticAt.pi
    intro k
    exact (projectiveAffineInsert_coordinate_analyticAt n i (j.succAbove k) z).div
      (projectiveAffineInsert_coordinate_analyticAt n i j z)
      ((mem_affineOverlap_iff n i j z).mp hz)
  exact (analyticOnNhd_congr (isOpen_affineOverlap n i j)
    (affineTransition_eq_rational_on n i j)).2 hg
private theorem cp_affine_cover (n : ℕ) (p : CP n) :
    ∃ i : Fin (n+1), p ∈ (affineChart n i).source := by
  induction p using Quotient.inductionOn with
  | _ v =>
      obtain ⟨i, hi⟩ := unitVector_exists_coordinate_ne_zero n v
      refine ⟨i, ?_⟩
      rw [(affineChart_characterization n i).1]
      change Quotient.mk (unitComplexOrbitRel n) v ∈
        projectiveAffineSource n i
      exact (mem_projectiveAffineSource_mk_iff n i v).2 hi
@[instance_reducible] private noncomputable def cpChartedSpaceCandidate (n : ℕ) :
    ChartedSpace (Fin n → ℂ) (CP n) where
  atlas := Set.range (affineChart n)
  chartAt p := affineChart n (Classical.choose (cp_affine_cover n p))
  mem_chart_source p := Classical.choose_spec (cp_affine_cover n p)
  chart_mem_atlas p := ⟨Classical.choose (cp_affine_cover n p), rfl⟩
private theorem affineChart_symm_apply
    (n : ℕ) (i : Fin (n+1)) (z : Fin n → ℂ) :
    (affineChart n i).symm z =
      projectivizeVector n (projectiveAffineInsert n i z)
        (projectiveAffineInsert_ne_zero n i z) :=
  (affineChart_characterization n i).2.2.2 z
private theorem affineChart_transition_source
    (n : ℕ) (i j : Fin (n+1)) :
    ((affineChart n i).symm.trans (affineChart n j)).source =
      affineOverlap n i j := by
  rw [OpenPartialHomeomorph.trans_source]
  change (affineChart n i).target ∩
    (affineChart n i).symm ⁻¹' (affineChart n j).source = _
  rw [(affineChart_characterization n i).2.1, Set.univ_inter]
  ext z
  rw [affineOverlap]
  change (affineChart n i).symm z ∈ (affineChart n j).source ↔ _
  rw [affineChart_symm_apply]
  rfl
private theorem affineChart_transition_apply
    (n : ℕ) (i j : Fin (n+1)) (z : Fin n → ℂ) :
    ((affineChart n i).symm.trans (affineChart n j)) z =
      affineTransition n i j z := by
  change affineChart n j ((affineChart n i).symm z) = _
  rw [affineChart_symm_apply]
  rfl
end Geometry.Equichordal

open Geometry.Equichordal

theorem _root_.P2M_Sol_8e5636e6d7c8433a91933fb2691bbbd0.solution (n : ℕ) :
    ∃ e : Fin (n + 1) → OpenPartialHomeomorph (CP n) (Fin n → ℂ),
      (∀ i, ProjectiveAffineChartCharacterization n i (e i)) ∧
      (∀ p : CP n, ∃ i, p ∈ (e i).source) ∧
      (∀ i j, AnalyticOnNhd ℂ ((e j) ∘ (e i).symm)
        (((e i).symm.trans (e j)).source)) ∧
      ∃ C : ChartedSpace (Fin n → ℂ) (CP n),
        letI := C
        IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ω (CP n) ∧
        C.atlas = Set.range e := by
  refine ⟨affineChart n, affineChart_characterization n, cp_affine_cover n, ?_,
    cpChartedSpaceCandidate n, ?_, rfl⟩
  · intro i j
    rw [affineChart_transition_source]
    convert affineChart_transition_analytic n i j using 1
    funext z
    exact congrArg (affineChart n j) (affineChart_symm_apply n i z)
  · let : ChartedSpace (Fin n → ℂ) (CP n) := cpChartedSpaceCandidate n
    apply isManifold_of_contDiffOn
    intro e e' he he'
    change e ∈ Set.range (affineChart n) at he
    change e' ∈ Set.range (affineChart n) at he'
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    have htransition : ContDiffOn ℂ ω (affineTransition n i j)
        (affineOverlap n i j) :=
      (affineChart_transition_analytic n i j).contDiffOn
        (isOpen_affineOverlap n i j).uniqueDiffOn
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      affineChart_transition_source]
    simp
    apply htransition.congr
    intro z _
    exact affineChart_transition_apply n i j z

