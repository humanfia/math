import Submission.Lib.SmoothZeroSurface.Charts
import Submission.Lib.SmoothZeroSurface.Section

-- Adapted from: here:o017

/-! # The embedded zero hypersurface of a transverse real-line section -/

namespace Submission.Lib.SmoothZeroSurface

open Set Filter Function Module Bundle
open scoped Manifold ContDiff Topology

noncomputable section

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem exists_coordinates_with_fst (L : E →L[ℝ] ℝ) (hL : L ≠ 0)
    (hdim : finrank ℝ E = finrank ℝ P + 1) : ∃ A : E ≃L[ℝ] ℝ × P, ∀ v, (A v).1 = L v := by
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  let a := (L v)⁻¹ • v
  have ha : L a = 1 := by simp [a, hv]
  let proj (x : E) : L.ker := ⟨x - L x • a, by simp [LinearMap.mem_ker, ha]⟩
  let A : E ≃ₗ[ℝ] ℝ × L.ker := {
    toFun x := (L x, proj x)
    invFun t := t.1 • a + t.2
    left_inv x := by change L x • a + (x - L x • a) = x; abel
    right_inv := by
      rintro ⟨t, w⟩
      have h : L (t • a + w) = t := by simp [ha, show L w = 0 from w.2]
      exact Prod.ext h (Subtype.ext (by change t • a + (w : E) - L (t • a + w) • a = w; rw [h]; abel))
    map_add' x y := Prod.ext (L.map_add _ _) (Subtype.ext (by change x + y - L (x+y) • a = _; simp [proj, add_smul]; abel))
    map_smul' r x := Prod.ext (L.map_smul _ _) (Subtype.ext (by change r • x - L (r • x) • a = _; simp [proj, smul_sub, smul_smul])) }
  have he := A.finrank_eq
  rw [finrank_prod, finrank_self] at he
  let B := LinearEquiv.ofFinrankEq (R := ℝ) L.ker P (by omega)
  exact ⟨(A.trans ((LinearEquiv.refl ℝ ℝ).prodCongr B)).toContinuousLinearEquiv, fun _ => rfl⟩

private theorem regular_equation_chart {f : E → ℝ} {U : Set E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) (hD : fderiv ℝ f x ≠ 0)
    (hdim : finrank ℝ E = finrank ℝ P + 1) :
    ∃ e : OpenPartialHomeomorph E (ℝ × P), x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ ∀ z, (e z).1 = f z := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨A, hA⟩ := exists_coordinates_with_fst (fderiv ℝ f x) hD hdim
  let B := (ContinuousLinearMap.snd ℝ ℝ P).comp A.toContinuousLinearMap
  let T (v : E) := (f v, B v)
  have hT : ContDiffOn ℝ ∞ T U := hf.prodMk B.contDiff.contDiffOn
  have hTx := hT.contDiffAt (ho.mem_nhds hx)
  have df := (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have hT' : HasFDerivAt T A.toContinuousLinearMap x := by
    have he : (fderiv ℝ f x).prod B = A.toContinuousLinearMap := by
      ext v <;> first | exact (hA v).symm | rfl
    rw [← he]
    exact df.prodMk B.hasFDerivAt
  let D := hTx.toOpenPartialHomeomorph T hT' (by simp)
  let W := U ∩ fderiv ℝ T ⁻¹' {L | ContinuousLinearMap.IsInvertible L}
  have hw : IsOpen W := (hT.fderiv_of_isOpen ho (m := 1) (by simp)).continuousOn.isOpen_inter_preimage
    ho ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let e := D.restr W
  have src : e.source = D.source ∩ W := D.restr_source' W hw
  have hx' : x ∈ e.source := by
    rw [src]
    exact ⟨hTx.mem_toOpenPartialHomeomorph_source hT' (by simp), hx, A, hT'.fderiv.symm⟩
  have hs : e.source ⊆ W := src ▸ inter_subset_right
  refine ⟨e, hx', fun z hz => (hs hz).1, hT.mono (fun z hz => (hs hz).1), ?_, fun _ => rfl⟩
  intro v hv
  have hu := hs (e.map_target hv)
  obtain ⟨A', hA'⟩ := hu.2
  have hTz := hT.contDiffAt (ho.mem_nhds hu.1)
  apply (e.contDiffAt_symm hv (f₀' := A') _ hTz).contDiffWithinAt
  rw [hA']
  exact (hTz.differentiableAt (by simp)).hasFDerivAt

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace ℝ V)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V I]

private def ambientChart (p : M) : OpenPartialHomeomorph M E where
  toPartialEquiv := extChartAt I p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  continuousOn_toFun := continuousOn_extChartAt p
  continuousOn_invFun := continuousOn_extChartAt_symm p

/-- Every transverse zero has a smooth ambient chart making the zero set a coordinate slice. -/
theorem exists_sliceChart_of_lineRegularAt (s : Cₛ^∞⟮I; ℝ, V⟯) {x : M} (hx : s x = 0)
    (hreg : LineRegularAt (I := I) s x) (hdim : finrank ℝ E = finrank ℝ P + 1) :
    ∃ D : SliceChart I {y | s y = 0} P, x ∈ D.e.source := by
  obtain ⟨p, hp, hd⟩ := hreg.resolve_left (not_ne_iff.mpr hx)
  let χ := ambientChart (I := I) p
  let e := trivializationAt ℝ V p
  let U := χ.target ∩ χ.symm ⁻¹' e.baseSet
  have hχ : χ x ∈ U := ⟨χ.map_source hp.1, by simpa [χ.left_inv hp.1] using hp.2⟩
  obtain ⟨φ, hφ, hsub, hsm, hinv, hfst⟩ := regular_equation_chart
    (isOpen_extChartAt_symm_preimage_inter p e.open_baseSet) (lineChartValue_contDiffOn s.contMDiff p)
    hχ hd hdim
  let D := χ.trans φ
  have hsχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    change ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I p) (extChartAt I p).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  refine ⟨⟨D, hsm.contMDiffOn.comp (hsχ.mono inter_subset_left) inter_subset_right,
    (contMDiffOn_extChartAt_symm p).comp (hinv.contMDiffOn.mono inter_subset_left) inter_subset_right, ?_⟩, hp.1, hφ⟩
  intro y hy
  have h := (hsub hy.2).2
  change χ.symm (χ y) ∈ e.baseSet at h
  rw [χ.left_inv hy.1] at h
  change s y = 0 ↔ (φ (χ y)).1 = 0
  rw [hfst]
  change s y = 0 ↔ (e ⟨χ.symm (χ y), s (χ.symm (χ y))⟩).2 = 0
  rw [χ.left_inv hy.1]
  exact (e.linearEquivAt ℝ y h).map_eq_zero_iff.symm

/-- The transverse zero set of a real line bundle is an embedded smooth hypersurface with
the subspace topology. -/
theorem smooth_hypersurface_of_regular_line_section (s : Cₛ^∞⟮I; ℝ, V⟯)
    (hreg : ∀ y, LineRegularAt (I := I) s y) (hdim : finrank ℝ E = finrank ℝ P + 1) :
    let S := {y | s y = 0}
    ∃ (_ : ChartedSpace P S) (_ : IsManifold 𝓘(ℝ, P) ∞ S),
      ContMDiff 𝓘(ℝ, P) I ∞ (Subtype.val : S → M) ∧
      ∀ x, Injective (mfderiv 𝓘(ℝ, P) I (Subtype.val : S → M) x) := by
  classical
  let S := {y | s y = 0}
  choose D hD using fun (x : S) => exists_sliceChart_of_lineRegularAt s x.2 (hreg x.1) hdim
  exact smooth_structure_of_slice_charts D hD

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
/-- The zero set is closed in the base, as can be checked in any line-bundle chart. -/
theorem isClosed_zeroSet_line_section (s : Cₛ^∞⟮I; ℝ, V⟯) : IsClosed {y | s y = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let e := trivializationAt ℝ V x
  have hm : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hscalar := (e.contMDiffOn_section_baseSet_iff.mp s.contMDiff.contMDiffOn).continuousOn.continuousAt
    (e.open_baseSet.mem_nhds hm)
  have hn : (e ⟨x, s x⟩).2 ≠ 0 := fun h => hx ((e.linearEquivAt ℝ x hm).map_eq_zero_iff.mp h)
  filter_upwards [e.open_baseSet.eventually_mem hm, hscalar.eventually_ne hn] with y hy h
  exact fun hs => h (by rw [show s y = 0 from hs]; exact (e.linearEquivAt ℝ y hy).map_zero)

/-- On a compact boundaryless three-manifold, every smooth real line bundle has a transverse
section whose zero set is a compact embedded smooth surface. -/
theorem exists_zero_surface_of_line_bundle [CompactSpace M] [T2Space M] (hdim : finrank ℝ E = 3) :
    ∃ s : Cₛ^∞⟮I; ℝ, V⟯, (∀ y, LineRegularAt (I := I) s y) ∧
      let S := {y | s y = 0}
      ∃ (_ : ChartedSpace (Fin 2 → ℝ) S) (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ S), CompactSpace S ∧
        ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ (Subtype.val : S → M) ∧
        ∀ x, Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (Subtype.val : S → M) x) := by
  obtain ⟨s, hs⟩ := exists_regular_line_section (I := I) (V := V)
  have hd : finrank ℝ E = finrank ℝ (Fin 2 → ℝ) + 1 := by simp [hdim]
  obtain ⟨C, hC, hval, hinj⟩ := smooth_hypersurface_of_regular_line_section s hs hd
  exact ⟨s, hs, C, hC, isCompact_iff_compactSpace.mp (isClosed_zeroSet_line_section s).isCompact, hval, hinj⟩

/-- Multiplicative real sign corresponding to an additive mod-two label. -/
def realParitySign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

private theorem parity_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

private theorem realParitySign_add (a b : ZMod 2) :
    realParitySign (a + b) = realParitySign a * realParitySign b := by
  rcases parity_cases a with rfl | rfl <;> rcases parity_cases b with rfl | rfl <;>
    simp [realParitySign, CharTwo.add_self_eq_zero]

/-- A mod-two edge cocycle is a coboundary off a compact embedded smooth surface.
Smooth real functions with those transition signs cut out the surface in each original chart. -/
theorem exists_surface_trivializing_sign_cocycle [CompactSpace M] [T2Space M] (hdim : finrank ℝ E = 3)
    {ι : Type*} (U : ι → Set M) (ho : ∀ i, IsOpen (U i)) (hu : ∀ y, ∃ i, y ∈ U i)
    (a : ι → ι → ZMod 2) (ha : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → a j k + a i j = a i k) :
    ∃ (S : Set M) (_ : ChartedSpace (Fin 2 → ℝ) S) (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ S),
      CompactSpace S ∧ ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ (Subtype.val : S → M) ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (Subtype.val : S → M) x)) ∧
      ∃ (t : ι → M → ℝ) (b : ι → M → ZMod 2),
        (∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (t i) (U i)) ∧
        (∀ i, ∀ y ∈ U i, t i y = 0 ↔ y ∈ S) ∧
        (∀ i j, ∀ y ∈ U i ∩ U j, t j y = realParitySign (a i j) * t i y) ∧
        (∀ i, ∀ y ∈ U i \ S, ∀ᶠ z in 𝓝 y, b i z = b i y) ∧
        ∀ i j, ∀ y ∈ (U i ∩ U j) \ S, b j y + b i y = a i j := by
  choose ind hi using hu
  let L := ContinuousLinearMap.mul ℝ ℝ
  let Z : VectorBundleCore ℝ M ℝ ι := {
    baseSet := U
    isOpen_baseSet := ho
    indexAt := ind
    mem_baseSet_at := hi
    coordChange i j _ := L (realParitySign (a i j))
    coordChange_self i y hy v := by
      have h := ha i i i ⟨y, ⟨hy, hy⟩, hy⟩
      have h0 : a i i = 0 := by simpa only [CharTwo.add_self_eq_zero] using h.symm
      change realParitySign (a i i) * v = v
      simp [h0, realParitySign]
    continuousOn_coordChange _ _ := continuousOn_const
    coordChange_comp i j k y hy v := by
      change realParitySign (a j k) * (realParitySign (a i j) * v) = realParitySign (a i k) * v
      rw [← mul_assoc, ← realParitySign_add, ha i j k ⟨y, hy⟩] }
  let : Z.IsContMDiff I ∞ := ⟨fun _ _ => contMDiffOn_const⟩
  obtain ⟨s, _, C, hC, hcomp, hval, hinj⟩ := exists_zero_surface_of_line_bundle (I := I) (V := Z.Fiber) hdim
  let S := {y | s y = 0}
  let (i : ι) : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  let t (i : ι) (y : M) := ((Z.localTriv i) ⟨y, s y⟩).2
  have ht (i : ι) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (t i) (U i) :=
    (Z.localTriv i).contMDiffOn_section_baseSet_iff.mp s.contMDiff.contMDiffOn
  have hz (i : ι) (y : M) (hy : y ∈ U i) : t i y = 0 ↔ y ∈ S :=
    ((Z.localTriv i).linearEquivAt ℝ y hy).map_eq_zero_iff
  have htrans (i j : ι) (y : M) (hy : y ∈ U i ∩ U j) : t j y = realParitySign (a i j) * t i y :=
    (Z.coordChange_comp (ind y) i j y ⟨⟨hi y, hy.1⟩, hy.2⟩ (s y)).symm
  let b (i : ι) (y : M) : ZMod 2 := if 0 < t i y then 0 else 1
  refine ⟨S, C, hC, hcomp, hval, hinj, t, b, ht, hz, htrans, ?_, ?_⟩
  · intro i y hy
    have hc := (ht i).continuousOn.continuousAt ((ho i).mem_nhds hy.1)
    rcases lt_or_gt_of_ne (fun he => hy.2 ((hz i y hy.1).mp he)) with hn | hp
    · filter_upwards [hc.eventually_lt_const hn] with z h
      simp [b, not_lt.mpr hn.le, not_lt.mpr h.le]
    · filter_upwards [hc.eventually_const_lt hp] with z h
      simp [b, hp, h]
  · intro i j y hy
    have h := htrans i j y hy.1
    have ne : t i y ≠ 0 := fun h => hy.2 ((hz i y hy.1.1).mp h)
    rcases parity_cases (a i j) with he | he
    · simp [he, realParitySign] at h
      simp [b, he, h, CharTwo.add_self_eq_zero]
    · simp [he, realParitySign] at h
      rcases lt_or_gt_of_ne ne with hn | hp
      · simp [b, h, he, hn, not_lt.mpr hn.le]
      · simp [b, h, he, hp, not_lt.mpr hp.le]

end
end Submission.Lib.SmoothZeroSurface
