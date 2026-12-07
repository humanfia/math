import Mathlib

-- Adapted from: here:o017

/-! # Transverse smooth sections of real line bundles -/

namespace Submission.Lib.SmoothZeroSurface

open Bundle Set Filter Function Module
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The affine functions tangent to a prescribed smooth scalar function are the image of
a smooth map into a space of one higher dimension. -/
theorem exists_regular_affine_perturbation {S : Set E} (ho : IsOpen S) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) :
    ∃ (c : ℝ) (L : E →L[ℝ] ℝ), ∀ x ∈ S, f x = c + L x → fderiv ℝ f x ≠ L := by
  let J (x : E) := (f x - fderiv ℝ f x x, fderiv ℝ f x)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen ho (by simp)
  have hJ : ContDiffOn ℝ ∞ J S := (hf.sub (hD.clm_apply contDiffOn_id)).prodMk hD
  have he : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
      finrank_linearMap, finrank_self, mul_one]
  have hdim : dimH S < (finrank ℝ (ℝ × (E →L[ℝ] ℝ)) : ℝ≥0∞) := calc
    _ ≤ dimH (univ : Set E) := dimH_mono (subset_univ _)
    _ = _ := Real.dimH_univ_eq_finrank E
    _ < _ := by rw [finrank_prod, finrank_self, he]; exact_mod_cast Nat.lt_add_of_pos_left Nat.one_pos
  obtain ⟨⟨c, L⟩, hc⟩ := ((hJ.differentiableOn (by simp)).dense_compl_image_of_dimH_lt_finrank hdim).nonempty
  refine ⟨c, L, fun x hx hv hL => hc ⟨x, hx, ?_⟩⟩
  simp [J, hL, hv]

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace ℝ V)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V I]

/-- Fiber component of a real-line section in the base and bundle charts centered at p. -/
def lineChartValue (p : M) (s : (y : M) → V y) (z : E) : ℝ :=
  let y := (extChartAt I p).symm z
  (trivializationAt ℝ V p ⟨y, s y⟩).2

/-- Points where the value or its first derivative in a local bundle chart is nonzero. -/
def LineRegularAt (s : (y : M) → V y) (y : M) : Prop :=
  s y ≠ 0 ∨ ∃ p : M, y ∈ (extChartAt I p).source ∩ (trivializationAt ℝ V p).baseSet ∧
    fderiv ℝ (lineChartValue (I := I) p s) (extChartAt I p y) ≠ 0

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem lineChartValue_contDiffOn {s : (y : M) → V y}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun y => TotalSpace.mk' ℝ y (s y))) (p : M) :
    ContDiffOn ℝ ∞ (lineChartValue (I := I) p s)
      ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' (trivializationAt ℝ V p).baseSet) :=
  ((trivializationAt ℝ V p).contMDiffOn_section_baseSet_iff.mp hs.contMDiffOn |>.comp
    ((contMDiffOn_extChartAt_symm p).mono inter_subset_left) inter_subset_right).contDiffOn

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem isOpen_extChartAt_symm_preimage_inter (p : M) {U : Set M} (hu : IsOpen U) :
    IsOpen ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U) :=
  (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hu

private theorem regular_in_chart [T2Space M] {p : M} (b : SmoothBumpFunction I p)
    (hb : tsupport b ⊆ (trivializationAt ℝ V p).baseSet) (s : Cₛ^∞⟮I; ℝ, V⟯) :
    ∃ s' : Cₛ^∞⟮I; ℝ, V⟯, ∀ y, (b y ≠ 0 ∨ LineRegularAt (I := I) s y) → LineRegularAt (I := I) s' y := by
  let χ := extChartAt I p
  let e := trivializationAt ℝ V p
  let S := χ.target ∩ χ.symm ⁻¹' support b
  let β (z : E) := b (χ.symm z)
  let g := lineChartValue (I := I) p s
  let f (z : E) := g z / (β z)^2
  have ho : IsOpen S := isOpen_extChartAt_symm_preimage_inter p b.isOpen_support
  have hβ : ContDiffOn ℝ ∞ β S :=
    (b.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt_symm p).mono inter_subset_left)).contDiffOn
  have hg : ContDiffOn ℝ ∞ g S :=
    (lineChartValue_contDiffOn s.contMDiff p).mono (fun _ h => ⟨h.1, hb (subset_closure h.2)⟩)
  have hβ0 (z : E) (hz : z ∈ S) : β z ≠ 0 := hz.2
  have hf : ContDiffOn ℝ ∞ f S := hg.div (hβ.pow 2) (fun z hz => pow_ne_zero _ (hβ0 z hz))
  obtain ⟨c, L, hreg⟩ := exists_regular_affine_perturbation ho hf
  let u (y : M) := e.symm y (c + L (χ y))
  let U := e.baseSet ∩ χ.source
  have hu : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun y => TotalSpace.mk' ℝ y (u y)) U := by
    intro y hy
    apply (e.contMDiffWithinAt_section_iff U hy.1).mpr
    have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ U := by
      apply (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).mono
      simpa only [U, χ, extChartAt_source] using (inter_subset_right : U ⊆ χ.source)
    have hg' := (contMDiffWithinAt_const (c := c)).add (L.contMDiff.contMDiffAt.comp_contMDiffWithinAt y
      (hχ y hy))
    exact hg'.congr (fun z hz => congrArg Prod.snd (e.apply_mk_symm hz.1 (c + L (χ z))))
      (congrArg Prod.snd (e.apply_mk_symm hy.1 (c + L (χ y))))
  let w : Cₛ^∞⟮I; ℝ, V⟯ := ⟨(b : M → ℝ) • u, b.contMDiff.contMDiffOn.smul_section_of_tsupport
    (e.open_baseSet.inter (isOpen_extChartAt_source p))
    (fun _ h => ⟨hb h, b.tsupport_subset_extChartAt_source h⟩) hu⟩
  let s' : Cₛ^∞⟮I; ℝ, V⟯ := ⟨fun y => s y - b y • w y,
    s.contMDiff.sub_section (b.contMDiff.smul_section w.contMDiff)⟩
  have compact_formula (z : E) (hz : z ∈ S) :
      lineChartValue (I := I) p s' z = (β z)^2 * (f z - (c + L z)) := by
    let y := χ.symm z
    have hbase : y ∈ e.baseSet := hb (subset_closure hz.2)
    let A := e.linearEquivAt ℝ y hbase
    change A (s y - b y • (b y • e.symm y (c + L (χ y)))) = _
    rw [map_sub, map_smul, map_smul, show A (e.symm y (c + L (χ y))) = _ from congrArg Prod.snd (e.apply_mk_symm hbase _)]
    change g z - β z * (β z * (c + L (χ (χ.symm z)))) = _
    rw [χ.right_inv hz.1]
    dsimp only [f]
    field_simp [hβ0 z hz]
  refine ⟨s', fun y h => ?_⟩
  by_cases hby : b y = 0
  · have hy := h.resolve_left (not_ne_iff.mpr hby)
    rcases hy with hy | ⟨a, ha, hd⟩
    · apply Or.inl
      change s y - b y • w y ≠ 0
      rwa [hby, zero_smul, sub_zero]
    · refine Or.inr ⟨a, ha, ?_⟩
      let ψ := extChartAt I a
      let e' := trivializationAt ℝ V a
      let T := ψ.target ∩ ψ.symm ⁻¹' e'.baseSet
      have ht : ψ y ∈ T := ⟨ψ.map_source ha.1, by simpa [ψ.left_inv ha.1] using ha.2⟩
      have htN := (isOpen_extChartAt_symm_preimage_inter a e'.open_baseSet).mem_nhds ht
      let v := lineChartValue (I := I) a s
      let v₁ := lineChartValue (I := I) a w
      let η (z : E) := b (ψ.symm z)
      have heq : lineChartValue (I := I) a s' =ᶠ[𝓝 (ψ y)] (fun z => v z - η z * v₁ z) := by
        filter_upwards [htN] with z hz
        let A' := e'.linearEquivAt ℝ (ψ.symm z) hz.2
        change A' (s (ψ.symm z) - b (ψ.symm z) • w (ψ.symm z)) = _
        rw [map_sub, map_smul]
        rfl
      have hv := ((lineChartValue_contDiffOn s.contMDiff a).differentiableOn (by simp) _ ht).differentiableAt htN
      have hw := ((lineChartValue_contDiffOn w.contMDiff a).differentiableOn (by simp) _ ht).differentiableAt htN
      have hη : DifferentiableAt ℝ η (ψ y) :=
        (((b.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn).differentiableOn
          (by simp) _ ht.1).differentiableAt ((isOpen_extChartAt_target a).mem_nhds ht.1)
      have hη0 : η (ψ y) = 0 := by simpa [η, ψ.left_inv ha.1] using hby
      have hw0 : v₁ (ψ y) = 0 := by
        change (e' ⟨ψ.symm (ψ y), b (ψ.symm (ψ y)) • u (ψ.symm (ψ y))⟩).2 = 0
        rw [ψ.left_inv ha.1, hby, zero_smul]
        exact (e'.linearEquivAt ℝ y ha.2).map_zero
      change lineChartValue (I := I) a w (ψ y) = 0 at hw0
      rw [heq.fderiv_eq]
      change fderiv ℝ (v - η * v₁) (ψ y) ≠ 0
      rw [fderiv_sub hv (hη.mul hw), fderiv_mul hη hw, hη0, hw0, zero_smul, zero_add, zero_smul, sub_zero]
      exact hd
  · by_cases hs' : s' y = 0
    · right
      have hys := b.tsupport_subset_extChartAt_source (subset_tsupport b hby)
      have hyb := hb (subset_tsupport b hby)
      refine ⟨p, ⟨hys, hyb⟩, ?_⟩
      let z := χ y
      have hz : z ∈ S := ⟨χ.map_source hys, by simpa [z, χ.left_inv hys] using hby⟩
      have hzero : lineChartValue (I := I) p s' z = 0 := by
        change (e ⟨χ.symm (χ y), s' (χ.symm (χ y))⟩).2 = 0
        rw [χ.left_inv hys, hs']
        exact (e.linearEquivAt ℝ y hyb).map_zero
      have hdiff : f z - (c + L z) = 0 :=
        (mul_eq_zero.mp ((compact_formula z hz).symm.trans hzero)).resolve_left (pow_ne_zero _ (hβ0 z hz))
      have hd := hreg z hz (sub_eq_zero.mp hdiff)
      have hN := ho.mem_nhds hz
      have hdf := ((hf.differentiableOn (by simp)) z hz).differentiableAt hN
      have hdb := ((hβ.differentiableOn (by simp)) z hz).differentiableAt hN
      have hL : DifferentiableAt ℝ (fun w => c + L w) z :=
        (differentiableAt_const c (𝕜 := ℝ) (x := z)).add L.differentiableAt
      have heq : lineChartValue (I := I) p s' =ᶠ[𝓝 z] (fun v => β v ^ 2 * (f v - (c + L v))) :=
        (ho.eventually_mem hz).mono (fun v hv => compact_formula v hv)
      change fderiv ℝ (lineChartValue (I := I) p s') z ≠ 0
      rw [heq.fderiv_eq]
      change fderiv ℝ (((β ^ 2) * (f - (fun w => c + L w)))) z ≠ 0
      rw [fderiv_mul (hdb.pow 2) (hdf.sub hL), Pi.sub_apply, hdiff, zero_smul, add_zero,
        fderiv_sub hdf hL, fderiv_const_add, L.fderiv]
      exact smul_ne_zero (pow_ne_zero _ (hβ0 z hz)) (sub_ne_zero.mpr hd)
    · exact Or.inl hs'

/-- A smooth real line bundle over a compact boundaryless manifold has a smooth section
whose local scalar equation has nonzero derivative at every zero. -/
theorem exists_regular_line_section [CompactSpace M] [T2Space M] :
    ∃ s : Cₛ^∞⟮I; ℝ, V⟯, ∀ y, LineRegularAt (I := I) s y := by
  classical
  let U (p : M) := (trivializationAt ℝ V p).baseSet
  obtain ⟨ι, b, hb⟩ := SmoothBumpCovering.exists_isSubordinate I (s := (univ : Set M))
    (U := U) isClosed_univ (fun p _ =>
      (trivializationAt ℝ V p).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p))
  let := b.fintype
  have step (J : Finset ι) : ∃ s : Cₛ^∞⟮I; ℝ, V⟯, ∀ y,
      (∃ i ∈ J, b i y ≠ 0) → LineRegularAt (I := I) s y := by
    induction J using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i J _ ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨s', hs'⟩ := regular_in_chart (b i) (hb i) s
      refine ⟨s', fun y ⟨j, hj, hby⟩ => hs' y ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl hby
      · exact Or.inr (hs y ⟨j, hj, hby⟩)
  obtain ⟨s, hs⟩ := step Finset.univ
  exact ⟨s, fun y => hs y ⟨_, Finset.mem_univ _, b.mem_support_ind y (mem_univ _)⟩⟩

end
end Submission.Lib.SmoothZeroSurface
