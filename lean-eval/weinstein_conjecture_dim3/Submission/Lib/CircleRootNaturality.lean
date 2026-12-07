import Submission.Lib.CircleRootObstruction

-- Adapted from: here:o017

/-! # Comparing square roots on different refinements of a circle cocycle -/

namespace Submission.Lib.CircleRootNaturality

open Set Filter Submission.Lib.TangentCircle Submission.Lib.CircleRootObstruction
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F K X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace X] [ChartedSpace K X]

private theorem mul_smooth {u v : X → ℂ} {s : Set X} (hu : ContMDiffOn J 𝓘(ℝ, ℂ) ∞ u s)
    (hv : ContMDiffOn J 𝓘(ℝ, ℂ) ∞ v s) : ContMDiffOn J 𝓘(ℝ, ℂ) ∞ (fun x => u x * v x) s :=
  (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2)).contMDiff.comp_contMDiffOn
    (hu.prodMk_space hv)

private theorem inv_smooth {u : X → ℂ} {s : Set X} (hu : ContMDiffOn J 𝓘(ℝ, ℂ) ∞ u s)
    (hne : ∀ x ∈ s, u x ≠ 0) : ContMDiffOn J 𝓘(ℝ, ℂ) ∞ (fun x => (u x)⁻¹) s := by
  intro x hx
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (u x) := contDiffAt_id.inv (hne x hx)
  exact h.contMDiffAt.comp_contMDiffWithinAt x (hu x hx)

private theorem local_branch {g : X → ℂ} {S : Set X} (hg : ContMDiffOn J 𝓘(ℝ, ℂ) ∞ g S)
    (ho : IsOpen S) (x : X) (hx : x ∈ S) (hne : g x ≠ 0) :
    ∃ (U : Set X) (t : X → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧
      ContMDiffOn J 𝓘(ℝ, ℂ) ∞ t U ∧ ∀ y ∈ U, t y ^ 2 = g y := by
  let v := g x
  have hv : v ≠ 0 := hne
  have hc := (hg.continuousOn.continuousAt (ho.mem_nhds hx)).div_const v
  have hpos : g x / v ∈ Complex.slitPlane := by simp [v, hne]
  have hb : ∀ᶠ y in 𝓝 x, g y / v ∈ Complex.slitPlane := hc.tendsto (Complex.isOpen_slitPlane.mem_nhds hpos)
  obtain ⟨U, hU, hu, hxU⟩ := eventually_nhds_iff.mp ((ho.eventually_mem hx).and hb)
  have hs : U ⊆ S := fun y hy => (hU y hy).1
  refine ⟨U, fun y => v ^ (2 : ℂ)⁻¹ * ((g y / v) ^ (2 : ℂ)⁻¹), hu, hxU, hs, ?_, ?_⟩
  · apply mul_smooth contMDiffOn_const
    intro y hy
    have hn := (hU y hy).2
    have ha : AnalyticAt ℂ (fun p : ℂ => p ^ (2 : ℂ)⁻¹) (g y / v) := analyticAt_id.cpow analyticAt_const hn
    have ha' : ContDiffAt ℝ ∞ (fun p : ℂ => p ^ (2 : ℂ)⁻¹) (g y / v) := ha.restrictScalars.contDiffAt
    have hdiv : ContDiff ℝ ∞ (fun p : ℂ => p / v) := contDiff_id.div_const v
    exact ha'.contMDiffAt.comp_contMDiffWithinAt y
      (hdiv.contMDiff.contMDiffAt.comp_contMDiffWithinAt y (hg.mono hs y hy))
  · intro y _
    rw [mul_pow, Complex.cpow_ofNat_inv_pow, Complex.cpow_ofNat_inv_pow]
    field_simp [hv]

/-- Any square root on a compact smooth pullback can be realized on a refinement of a
prescribed cover, with exactly the parent charts assigned to that cover. -/
theorem root_over_prescribed_cover [CompactSpace X] (c : CircleCocycle I M) {f : X → M}
    (hf : ContMDiff J I ∞ f) (hroot : c.HasSquareRootOver J f)
    {n : ℕ} (U : Fin n → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (a : Fin n → Fin c.size) (ha : ∀ i, MapsTo f (U i) (c.baseSet (a i))) :
    ∃ (D : CircleCocycle J X) (r : Fin D.size → Fin n), (∀ i, D.baseSet i ⊆ U (r i)) ∧
      ∀ i j, ∀ x ∈ D.baseSet i ∩ D.baseSet j, D.change i j x ^ 2 = c.change (a (r i)) (a (r j)) (f x) := by
  classical
  obtain ⟨d, b, hb, hsq⟩ := hroot
  choose u hu using hc
  choose v hv using d.cover
  let S (x : X) := U (u x) ∩ d.baseSet (v x)
  have into (x : X) : MapsTo f (S x) (c.baseSet (a (u x)) ∩ c.baseSet (b (v x))) :=
    fun _ hy => ⟨ha _ hy.1, hb _ hy.2⟩
  have localData (x : X) := local_branch ((c.smooth_change (a (u x)) (b (v x))).comp hf.contMDiffOn (into x))
    ((ho _).inter (d.isOpen_baseSet _)) x (show x ∈ S x from ⟨hu x, hv x⟩)
    (norm_ne_zero_iff.mp (by rw [Function.comp_apply, c.norm_change _ _ _ (into x ⟨hu x, hv x⟩)]; exact one_ne_zero))
  choose V t vo vx vs ts t2 using localData
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V vo (fun y _ => mem_iUnion.mpr ⟨y, vx y⟩)
  let e := (Fintype.equivFin s).symm
  let p (i : Fin (Fintype.card s)) : X := e i
  let W i := V (p i)
  let r i := u (p i)
  let l i := v (p i)
  let q i := t (p i)
  have sub (i) {x : X} (hx : x ∈ W i) : x ∈ U (r i) ∩ d.baseSet (l i) := vs (p i) hx
  have tq (i) (x : X) (hx : x ∈ W i) : q i x ^ 2 = c.change (a (r i)) (b (l i)) (f x) := t2 (p i) x hx
  have qnorm (i) (x : X) (hx : x ∈ W i) : ‖q i x‖ = 1 := by
    have h : ‖q i x‖ ^ 2 = 1 := by rw [← norm_pow, tq i x hx, c.norm_change _ _ _ (into (p i) (vs _ hx))]
    exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (q i x)])
  have qne (i) (x : X) (hx : x ∈ W i) : q i x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [qnorm i x hx]; exact one_ne_zero)
  let z i j (x : X) := q i x * d.change (l i) (l j) x / q j x
  refine ⟨⟨_, W, fun i => vo (p i), ?_, z, ?_, ?_, ?_, ?_⟩, r, fun i _ h => (sub i h).1, ?_⟩
  · intro x
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨e.symm ⟨j, hj⟩, by simpa [W, p] using h⟩
  · intro i j
    have hi := (ts (p i)).mono (inter_subset_left (t := W j))
    have hj := (ts (p j)).mono (inter_subset_right (s := W i))
    have hd := (d.smooth_change (l i) (l j)).mono (fun x (h : x ∈ W i ∩ W j) =>
      ⟨(sub i h.1).2, (sub j h.2).2⟩)
    simpa only [z, div_eq_mul_inv] using
      mul_smooth (mul_smooth hi hd) (inv_smooth hj (fun x hx => qne j x hx.2))
  · intro i j x hx
    simp only [z, norm_div, norm_mul, qnorm i x hx.1, qnorm j x hx.2,
      d.norm_change _ _ x ⟨(sub i hx.1).2, (sub j hx.2).2⟩, mul_one, div_one]
  · intro i x hx
    simp [z, d.change_self _ x (sub i hx).2, qne i x hx]
  · intro i j k x hx
    have h := d.change_comp (l i) (l j) (l k) x ⟨⟨(sub i hx.1.1).2, (sub j hx.1.2).2⟩, (sub k hx.2).2⟩
    dsimp only [z]
    field_simp [qne j x hx.1.2, qne k x hx.2]
    grind only
  · intro i j x hx
    let P := a (r i)
    let Q := a (r j)
    let P' := b (l i)
    let Q' := b (l j)
    have hP : f x ∈ c.baseSet P := ha _ (sub i hx.1).1
    have hQ : f x ∈ c.baseSet Q := ha _ (sub j hx.2).1
    have hP' : f x ∈ c.baseSet P' := hb _ (sub i hx.1).2
    have hQ' : f x ∈ c.baseSet Q' := hb _ (sub j hx.2).2
    change (q i x * d.change (l i) (l j) x / q j x)^2 = c.change P Q (f x)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (qne j x hx.2)), mul_pow, tq i x hx.1,
      tq j x hx.2, hsq _ _ x ⟨(sub i hx.1).2, (sub j hx.2).2⟩]
    change c.change P P' (f x) * c.change P' Q' (f x) = c.change P Q (f x) * c.change Q Q' (f x)
    rw [mul_comm, c.change_comp _ _ _ _ ⟨⟨hP, hP'⟩, hQ'⟩,
      ← c.change_comp _ _ _ _ ⟨⟨hP, hQ⟩, hQ'⟩, mul_comm]

/-- The pullback cocycle uses the inverse images of the original charts. -/
def pullCocycle (c : CircleCocycle I M) {f : X → M} (hf : ContMDiff J I ∞ f) : CircleCocycle J X where
  size := c.size
  baseSet i := f ⁻¹' c.baseSet i
  isOpen_baseSet i := (c.isOpen_baseSet i).preimage hf.continuous
  cover x := c.cover (f x)
  change i j := c.change i j ∘ f
  smooth_change i j := (c.smooth_change i j).comp hf.contMDiffOn (fun _ h => h)
  norm_change i j x hx := c.norm_change i j (f x) hx
  change_self i x hx := c.change_self i (f x) hx
  change_comp i j k x hx := c.change_comp i j k (f x) hx

/-- Pull back the chosen square-root branches along a smooth map. -/
def pullRootCharts {c : CircleCocycle I M} (A : RootCharts c) {f : X → M} (hf : ContMDiff J I ∞ f) :
    RootCharts (pullCocycle c hf) where
  size := A.size
  U i := f ⁻¹' A.U i
  isOpen i := (A.isOpen i).preimage hf.continuous
  cover x := A.cover (f x)
  parent := A.parent
  subset i _ h := A.subset i h
  root i j := A.root i j ∘ f
  smooth i j := (A.smooth i j).comp hf.contMDiffOn (fun _ h => h)
  square i j x hx := A.square i j (f x) hx
  self i x hx := A.self i (f x) hx

private theorem constant_on_refined_pairs {n : ℕ} [CompactSpace X] [T2Space X] {α : Type*}
    (U : Fin n → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (a : Fin n → Fin n → X → α)
    (ha : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, a i j y = a i j x) :
    ∃ (m : ℕ) (W : Fin m → Set X) (r : Fin m → Fin n) (v : Fin m → Fin m → α),
      (∀ i, IsOpen (W i)) ∧ (∀ x, ∃ i, x ∈ W i) ∧ (∀ i, W i ⊆ U (r i)) ∧
      ∀ i j, ∀ x ∈ W i ∩ W j, a (r i) (r j) x = v i j := by
  classical
  obtain ⟨V, hcov, hopen, hsub⟩ := exists_iUnion_eq_closure_subset ho (fun _ => Set.toFinite _)
    (iUnion_eq_univ_iff.mpr hc)
  choose r hr using iUnion_eq_univ_iff.mp hcov
  have near (x : X) (i j : Fin n) : ∀ᶠ y in 𝓝 x, y ∈ V i ∩ V j → a i j y = a i j x := by
    by_cases h : x ∈ closure (V i ∩ V j)
    · have hx : x ∈ U i ∩ U j :=
        ⟨hsub i (closure_mono inter_subset_left h), hsub j (closure_mono inter_subset_right h)⟩
      exact (ha i j x hx).mono fun _ h' _ => h'
    · filter_upwards [isClosed_closure.isOpen_compl.eventually_mem h] with y hy hs
      exact (hy (subset_closure hs)).elim
  have neighborhoods (x : X) : ∃ W : Set X, (∀ y ∈ W, y ∈ V (r x) ∧
      ∀ i j, y ∈ V i ∩ V j → a i j y = a i j x) ∧ IsOpen W ∧ x ∈ W := by
    apply eventually_nhds_iff.mp
    exact ((hopen (r x)).eventually_mem (hr x)).and
      (eventually_all.mpr fun i => eventually_all.mpr (near x i))
  choose W hW wo wx using neighborhoods
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W wo (fun y _ => mem_iUnion.mpr ⟨y, wx y⟩)
  let e := (Fintype.equivFin s).symm
  let p (i : Fin (Fintype.card s)) : X := e i
  refine ⟨_, fun i => W (p i), fun i => r (p i), fun i j => a (r (p i)) (r (p j)) (p i),
    fun i => wo (p i), ?_, fun i x hx => hsub _ (subset_closure (hW _ x hx).1), ?_⟩
  · intro x
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨e.symm ⟨j, hj⟩, by simpa [p] using h⟩
  · intro i j x hx
    exact (hW (p i) x hx.1).2 _ _ ⟨(hW _ x hx.1).1, (hW _ x hx.2).1⟩

/-- Vanishing of the pulled-back sign obstruction on a finite refinement. -/
def HasSignCoboundary {c : CircleCocycle I M} (A : RootCharts c) (f : X → M) : Prop :=
  ∃ (n : ℕ) (U : Fin n → Set X) (r : Fin n → Fin A.size) (b : Fin n → Fin n → ZMod 2),
    (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧ (∀ i, MapsTo f (U i) (A.U (r i))) ∧
    ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, A.defect (r i) (r j) (r k) (f x) =
      RootCharts.paritySign (b j k + b i j + b i k)

/-- A smooth pullback on a compact Hausdorff manifold has a square root exactly when
the mod-two sign obstruction of the chosen branches is a coboundary on some finite refinement. -/
theorem root_iff_signCoboundary [CompactSpace X] [T2Space X] {c : CircleCocycle I M} (A : RootCharts c)
    {f : X → M} (hf : ContMDiff J I ∞ f) : c.HasSquareRootOver J f ↔ HasSignCoboundary A f := by
  classical
  constructor
  · intro hr
    let B := pullRootCharts A hf
    obtain ⟨D, r, hsub, hD⟩ := root_over_prescribed_cover c hf hr B.U B.isOpen B.cover A.parent
      (fun i _ hx => A.subset i hx)
    let q i j (x : X) := A.root (r i) (r j) (f x)
    let h i j (x : X) := D.change i j x / q i j x
    have mem (i) {x : X} (hx : x ∈ D.baseSet i) : f x ∈ A.U (r i) := hsub i hx
    have neq (i j) (x : X) (hx : x ∈ D.baseSet i ∩ D.baseSet j) : q i j x ≠ 0 :=
      A.root_ne_zero _ _ _ ⟨mem i hx.1, mem j hx.2⟩
    have square (i j) (x : X) (hx : x ∈ D.baseSet i ∩ D.baseSet j) : h i j x ^ 2 = 1 := by
      dsimp only [h]
      rw [div_pow, hD i j x hx, ← A.square _ _ _ ⟨mem i hx.1, mem j hx.2⟩,
        div_self (pow_ne_zero _ (neq i j x hx))]
    have lc (i j) (x : X) (hx : x ∈ D.baseSet i ∩ D.baseSet j) :
        ∀ᶠ y in 𝓝 x, h i j y = h i j x := by
      have ho := (D.isOpen_baseSet i).inter (D.isOpen_baseSet j)
      have hq := (B.smooth (r i) (r j)).continuousOn.mono (inter_subset_inter (hsub i) (hsub j))
      have hh : ContinuousAt (h i j) x :=
        ((D.smooth_change i j).continuousOn.continuousAt (ho.mem_nhds hx)).div
          (hq.continuousAt (ho.mem_nhds hx)) (neq i j x hx)
      rcases sq_eq_one_iff.mp (square i j x hx) with hp | hn
      · have ne : h i j x ≠ -1 := by rw [hp]; norm_num
        filter_upwards [ho.eventually_mem hx, hh.eventually_ne ne] with y hy hne
        exact ((sq_eq_one_iff.mp (square i j y hy)).resolve_right hne).trans hp.symm
      · have ne : h i j x ≠ 1 := by rw [hn]; norm_num
        filter_upwards [ho.eventually_mem hx, hh.eventually_ne ne] with y hy hne
        exact ((sq_eq_one_iff.mp (square i j y hy)).resolve_left hne).trans hn.symm
    have product (i j k) (x : X) (hx : x ∈ D.baseSet i ∩ D.baseSet j ∩ D.baseSet k) :
        A.defect (r i) (r j) (r k) (f x) = h j k x * h i j x * h i k x := by
      have hjk := neq j k x ⟨hx.1.2, hx.2⟩
      have hij := neq i j x hx.1
      have hik := neq i k x ⟨hx.1.1, hx.2⟩
      have hcomp := D.change_comp i j k x hx
      have hdef : h j k x * h i j x * A.defect (r i) (r j) (r k) (f x) = h i k x := by
        change D.change j k x / q j k x * (D.change i j x / q i j x) *
          (q j k x * q i j x / q i k x) = D.change i k x / q i k x
        field_simp [hjk, hij, hik]
        grind only
      calc
        _ = (h j k x)^2 * (h i j x)^2 * A.defect (r i) (r j) (r k) (f x) := by
          rw [square j k x ⟨hx.1.2, hx.2⟩, square i j x hx.1, one_mul, one_mul]
        _ = _ := by rw [← hdef]; ring
    obtain ⟨n, W, a, z, wo, wc, ws, hz⟩ := constant_on_refined_pairs D.baseSet D.isOpen_baseSet D.cover h lc
    let b (i j : Fin n) : ZMod 2 := if z i j = 1 then 0 else 1
    have sign (i j) (x : X) (hx : x ∈ W i ∩ W j) : RootCharts.paritySign (b i j) = h (a i) (a j) x := by
      have he := hz i j x hx
      rcases sq_eq_one_iff.mp (square (a i) (a j) x ⟨ws i hx.1, ws j hx.2⟩) with hp | hn
      · simp [b, RootCharts.paritySign, hp, he.symm.trans hp]
      · norm_num [b, RootCharts.paritySign, hn, he.symm.trans hn]
    refine ⟨n, W, fun i => r (a i), b, wo, wc, fun i _ hx => mem _ (ws i hx), ?_⟩
    intro i j k x hx
    rw [RootCharts.paritySign_add, RootCharts.paritySign_add, sign j k x ⟨hx.1.2, hx.2⟩,
      sign i j x hx.1, sign i k x ⟨hx.1.1, hx.2⟩]
    exact product _ _ _ x ⟨⟨ws _ hx.1.1, ws _ hx.1.2⟩, ws _ hx.2⟩
  · rintro ⟨n, U, r, b, ho, hc, hs, he⟩
    let B := (pullRootCharts A hf).refine U ho hc r hs
    have hw : B.RepresentsDefect (B.coboundary (fun p => b p.1 p.2)) := fun t x hx =>
      he t.val.1 t.val.2.1 t.val.2.2 x hx
    exact B.hasSquareRoot_of_coboundary _ hw ⟨_, rfl⟩

end Submission.Lib.CircleRootNaturality
