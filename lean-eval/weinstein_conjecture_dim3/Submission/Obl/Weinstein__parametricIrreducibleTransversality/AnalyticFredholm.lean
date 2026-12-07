import Submission.Obl.Weinstein__parametricIrreducibleTransversality.AnalyticCritical

/-! # Regular values of analytic Fredholm maps

Split off the range and kernel of the derivative at a critical point. At nearby points
with kernel of the same dimension the map is stationary along the finite-dimensional
slice over each fixed range coordinate. Compactness in that coordinate makes the
local critical image closed, and countability of each slice image rules out interior.
-/
noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality

open Function Filter Set TopologicalSpace Metric
open scoped Topology ContDiff

variable {E F R K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem meagre_image_of_locally_meagre {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SecondCountableTopology X] {s : Set X} {f : X → Y}
    (h : ∀ x ∈ s, ∃ b : Set Y, IsMeagre b ∧ ∀ᶠ y in 𝓝[s] x, f y ∈ b) :
    IsMeagre (f '' s) := by
  classical
  choose! b hb hn using h
  obtain ⟨t, ht, htc, hcov⟩ := countable_cover_nhdsWithin (f := fun x => f ⁻¹' b x) hn
  apply IsMeagre.mono _ (isMeagre_biUnion htc fun x hx => hb x (ht hx))
  rintro _ ⟨x,hx,rfl⟩
  rcases mem_iUnion₂.mp (hcov hx) with ⟨z,hz,hxz⟩
  exact mem_iUnion₂.mpr ⟨z,hz,hxz⟩

private theorem vertical_derivative_zero [FiniteDimensional ℝ K]
    (D : E →L[ℝ] F) [FiniteDimensional ℝ D.ker] (q : F →L[ℝ] R) (p : E →L[ℝ] K)
    (T : R × K →L[ℝ] F) (hinj : Injective ((q.comp D).prod p))
    (hchain : ∀ v, T (q (D v), p v) = D v)
    (hdim : Module.finrank ℝ D.ker = Module.finrank ℝ K) :
    T.comp (ContinuousLinearMap.inr ℝ R K) = 0 := by
  let P := p.toLinearMap.comp D.ker.subtype
  have hi : Injective P := by
    intro v w he
    apply Subtype.ext
    apply hinj
    change (q (D v), p v) = (q (D w), p w)
    rw [show D v = 0 from v.2, show D w = 0 from w.2]
    exact Prod.ext rfl he
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  ext1 z
  obtain ⟨v, rfl⟩ := hs z
  have hv := hchain v
  rw [show D v = 0 from v.2, map_zero] at hv
  exact hv

private theorem slice_stationary_image [CompleteSpace F] [FiniteDimensional ℝ K]
    (q : F →L[ℝ] R) (hq : ∃ v : F, v ≠ 0 ∧ q v = 0)
    (H : R × K → F) (z : R × K) {ε : ℝ}
    (hH : ∀ a ∈ closedBall z ε, ContDiffAt ℝ ω H a) :
    ∃ b : Set F, IsNowhereDense b ∧ ∀ a ∈ closedBall z ε,
      q (H a) = a.1 → (fderiv ℝ H a).comp (.inr ℝ R K) = 0 → H a ∈ b := by
  let V (a : R × K) := (fderiv ℝ H a).comp (.inr ℝ R K)
  let A := closedBall z ε
  let S := closedBall z.2 ε
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall z.2 ε)
  let j (y : F × S) : R × K := (q y.1, y.2.val)
  have hj : Continuous j := (q.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  let B := {y : F × S | j y ∈ A ∧ (H (j y), V (j y)) = (y.1, 0)}
  let b := Prod.fst '' B
  have hc : IsClosed b := by
    apply isClosedMap_fst_of_compactSpace
    have hjA : IsClosed (j ⁻¹' A) := isClosed_closedBall.preimage hj
    apply hjA.isClosed_eq _ (continuous_fst.prodMk continuous_const).continuousOn
    intro y hy
    apply ContinuousAt.continuousWithinAt
    have h := hH (j y) hy
    have hV : ContinuousAt V (j y) :=
      ((h.fderiv_right (m := ω) (by simp)).continuousAt).clm_comp continuousAt_const
    exact ((h.continuousAt.prodMk hV).comp hj.continuousAt)
  refine ⟨b, ?_, ?_⟩
  · change interior (closure b) = ∅
    rw [hc.closure_eq, eq_empty_iff_forall_notMem]
    intro y hy
    let k (w : K) : R × K := (q y, w)
    let U := {w : K | k w ∈ A ∧ V (k w) = 0}
    have hk (w : K) : HasFDerivAt k (.inr ℝ R K) w :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id w)
    have hcount : ((H ∘ k) '' U).Countable := by
      apply countable_stationary_values
      intro w hw
      have h := hH _ hw.1
      refine ⟨h.comp w (contDiffAt_const.prodMk contDiffAt_id), ?_⟩
      simpa only [(hk w).fderiv] using
        ((h.differentiableAt (by simp)).hasFDerivAt.comp w (hk w)).fderiv.trans hw.2
    obtain ⟨v, hv, hqv⟩ := hq
    let line (t : ℝ) := y + t • v
    have hline : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
    have hi : Injective line := fun t u h => smul_left_inj hv |>.mp (add_left_cancel h)
    let T := line ⁻¹' ((H ∘ k) '' U)
    have h0 : ((0 : ℝ) ∈ line ⁻¹' interior b) := by simpa [line] using hy
    obtain ⟨t, ht, hb⟩ := ((hcount.preimage hi).dense_compl ℝ).exists_mem_open
      (isOpen_interior.preimage hline) ⟨0,h0⟩
    obtain ⟨⟨a,w⟩, hw, he⟩ := interior_subset hb
    change a = line t at he
    subst a
    have eq : j (line t, w) = k w.val := by simp [j,k,line,hqv]
    change j (line t, w) ∈ A ∧ (H (j (line t,w)), V (j (line t,w))) = (line t,0) at hw
    rw [eq] at hw
    exact ht ⟨w.val, ⟨hw.1, congrArg Prod.snd hw.2⟩, congrArg Prod.fst hw.2⟩
  · intro a ha hqA hV
    have hS : a.2 ∈ S := (le_max_right _ _).trans (show max (dist a.1 z.1) (dist a.2 z.2) ≤ ε from ha)
    refine ⟨(H a, ⟨a.2,hS⟩), ?_, rfl⟩
    have eq : j (H a, ⟨a.2,hS⟩) = a := Prod.ext hqA rfl
    change j _ ∈ A ∧ (H (j _), V (j _)) = _
    rw [eq]
    exact ⟨ha,Prod.ext rfl hV⟩

private theorem graph_chart [CompleteSpace E] [CompleteSpace F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ω f x) (L : E →L[ℝ] F) (hL : HasFDerivAt f L x)
    (hFr : L.IsFredholm) :
    let q := hFr.closedComplemented_range.choose
    let p := hFr.closedComplemented_ker.choose
    ∃ e : OpenPartialHomeomorph E (L.range × L.ker), x ∈ e.source ∧
      (∀ y, e y = (q (f y), p y)) ∧ ContDiffAt ℝ ω e.symm (e x) := by
  let hR := hFr.closedComplemented_range
  let hK := hFr.closedComplemented_ker
  let q := hR.choose
  let p := hK.choose
  let : CompleteSpace L.range := hFr.isClosed_range.completeSpace_coe
  let : CompleteSpace L.ker := L.isClosed_ker.completeSpace_coe
  have hqL : q.comp L = L.rangeRestrict := ContinuousLinearMap.ext (fun y => hR.choose_spec (L.rangeRestrict y))
  have hr : (q.comp L).range = ⊤ := by
    rw [hqL, LinearMap.range_eq_top]
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  have hp : p.range = ⊤ := LinearMap.range_eq_of_proj hK.choose_spec
  have hker : (q.comp L).ker = L.ker := by
    rw [hqL]
    ext v
    exact Subtype.ext_iff
  have hc : IsCompl (q.comp L).ker p.ker := by rw [hker]; exact LinearMap.isCompl_of_proj hK.choose_spec
  let A := (q.comp L).equivProdOfSurjectiveOfIsCompl p hr hp hc
  let P (y : E) := (q (f y), p y)
  have ha : ContDiffAt ℝ ω P x := (q.contDiff.contDiffAt.comp x hf).prodMk p.contDiff.contDiffAt
  have hd : HasFDerivAt P (A : E →L[ℝ] _) x := (q.hasFDerivAt.comp x hL).prodMk p.hasFDerivAt
  let e := ha.toOpenPartialHomeomorph P hd (by simp)
  exact ⟨e, ha.mem_toOpenPartialHomeomorph_source hd (by simp), fun _ => rfl, ha.to_localInverse hd (by simp)⟩

private theorem normal_projection_kernel (L : E →L[ℝ] F) (hr : L.range.ClosedComplemented)
    (hns : ¬Surjective L) :
    ∃ v : F, v ≠ 0 ∧ hr.choose v = 0 := by
  obtain ⟨w, hw⟩ : ∃ w : F, w ∉ L.range := by
    simpa [LinearMap.mem_range] using not_forall.mp hns
  let v := w - (hr.choose w : F)
  refine ⟨v, fun he => hw ((sub_eq_zero.mp he) ▸ (hr.choose w).property), ?_⟩
  change hr.choose (w - _) = 0
  rw [map_sub, hr.choose_spec, sub_self]

private theorem local_fredholm_critical_values [CompleteSpace E] [CompleteSpace F]
    {f : E → F} {s : Set E} {x : E} (hx : x ∈ s)
    (hf : ∀ y ∈ s, ContDiffAt ℝ ω f y ∧ (fderiv ℝ f y).IsFredholm)
    (hn : ¬ Surjective (fderiv ℝ f x))
    (hd : ∀ y ∈ s, Module.finrank ℝ (fderiv ℝ f y).ker = Module.finrank ℝ (fderiv ℝ f x).ker) :
    ∃ b : Set F, IsNowhereDense b ∧ ∀ᶠ y in 𝓝[s] x, f y ∈ b := by
  let L := fderiv ℝ f x
  obtain ⟨hxA, hxF⟩ := hf x hx
  let q := hxF.closedComplemented_range.choose
  let p := hxF.closedComplemented_ker.choose
  let : FiniteDimensional ℝ L.ker := hxF.finite_ker
  obtain ⟨e, hs, he, heA⟩ := graph_chart hxA L (hxA.differentiableAt (by simp)).hasFDerivAt hxF
  let H := f ∘ e.symm
  have hec : ContinuousAt e x := e.continuousAt hs
  have heq (y : E) (hy : y ∈ e.source) : H (e y) = f y := congrArg f (e.left_inv hy)
  have hH : ContDiffAt ℝ ω H (e x)  := by
    apply ContDiffAt.comp (e x) _ heA
    rwa [e.left_inv hs]
  obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hH.eventually (by simp))
  obtain ⟨b, hb, hmem⟩ := slice_stationary_image q
    (normal_projection_kernel L hxF.closedComplemented_range hn) H (e x) hball
  refine ⟨b,hb,?_⟩
  have hnear := hec.tendsto.eventually (Metric.closedBall_mem_nhds (e x) hε)
  have hnear' := hec.tendsto.eventually (heA.eventually (by simp))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnear,
    eventually_nhdsWithin_of_eventually_nhds hnear',
    eventually_nhdsWithin_of_eventually_nhds (e.open_source.mem_nhds hs), self_mem_nhdsWithin]
    with y hyb hya hys hy
  obtain ⟨hyA, hyF⟩ := hf y hy
  have D := (hyA.differentiableAt (by simp)).hasFDerivAt
  let L' := fderiv ℝ f y
  let : FiniteDimensional ℝ L'.ker := hyF.finite_ker
  let J := (q.comp L').prod p
  have dJ : HasFDerivAt e J y := by
    rw [show (⇑e : E → L.range × L.ker) = (fun a => (q (f a), p a)) from funext he]
    exact (q.hasFDerivAt.comp y D).prodMk p.hasFDerivAt
  have hinv := (hya.differentiableAt (by simp)).hasFDerivAt.comp y dJ
  have hevent : (e.symm ∘ e) =ᶠ[𝓝 y] id := e.eventually_left_inverse hys
  have hid : HasFDerivAt id ((fderiv ℝ e.symm (e y)).comp J) y :=
    hinv.congr_of_eventuallyEq hevent.symm
  have hJ : Injective J := by
    apply Injective.of_comp (f := fderiv ℝ e.symm (e y))
    change Injective ((fderiv ℝ e.symm (e y)).comp J)
    rw [← hid.fderiv, fderiv_id]
    exact injective_id
  have dH := ((show ContDiffAt ℝ ω H (e y) from hball hyb).differentiableAt (by simp)).hasFDerivAt
  have hchain : HasFDerivAt f ((fderiv ℝ H (e y)).comp J) y :=
    (dH.comp y dJ).congr_of_eventuallyEq (hevent.fun_comp f).symm
  rw [← heq y hys]
  apply hmem _ hyb
  · rw [heq y hys,he]
  · exact vertical_derivative_zero L' q p _ hJ (fun v => DFunLike.congr_fun hchain.fderiv.symm v) (hd y hy)

/-- The critical values of an analytic Fredholm map on a second-countable Banach space
form a meagre set. Only its behavior at the specified critical points is required. -/
theorem analytic_fredholm_critical_values [CompleteSpace E] [CompleteSpace F]
    [SecondCountableTopology E] {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffAt ℝ ω f x ∧ (fderiv ℝ f x).IsFredholm ∧
      ¬ Surjective (fderiv ℝ f x)) : IsMeagre (f '' s) := by
  let S (n : ℕ) := {x ∈ s | Module.finrank ℝ (fderiv ℝ f x).ker = n}
  apply IsMeagre.mono (s := ⋃ n, f '' S n)
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_iUnion.mpr ⟨_,x,⟨hx,rfl⟩,rfl⟩
  apply isMeagre_iUnion
  intro n
  apply meagre_image_of_locally_meagre
  intro x hx
  obtain ⟨b,hb,hn⟩ := local_fredholm_critical_values (s := S n) hx
    (fun y hy => ⟨(hf y hy.1).1, (hf y hy.1).2.1⟩) (hf x hx.1).2.2
    (fun y hy => hy.2.trans hx.2.symm)
  exact ⟨b,hb.isMeagre,hn⟩

end Submission.Obl.Weinstein__parametricIrreducibleTransversality
