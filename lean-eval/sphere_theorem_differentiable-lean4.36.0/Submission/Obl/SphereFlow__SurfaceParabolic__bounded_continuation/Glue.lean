import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Jets

/-!
# Terminal limits and gluing across a time slice

* `glue_contDiffOn`: a continuous function, smooth on both sides of a time slice, whose derivatives
  of every order extend continuously across the slice, is smooth.
* `terminal_limit`: with bounds on all spatial derivatives near the end time `T`, the spatial jets
  converge as `t → T⁻` to the jets of a smooth limit profile.
* `jet_continuousOn_of_within`: spatial jets of a function smooth up to the initial time are
  continuous up to that time.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Auxiliary lemmas (tag `Glu`) -/

/-- Spaces of multilinear forms on a finite-dimensional space are finite-dimensional. -/
theorem Glu_finDim (i : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin i => E) ℝ) :=
  FiniteDimensional.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ) (A := ℝ))
    ContinuousMultilinearMap.toMultilinearMap_injective

/-- On an open set where `f` is smooth, `Dᵐf` has derivative `(Dᵐ⁺¹f x).curryLeft`. -/
theorem Glu_hasFDerivAt_iteratedFDeriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {s : Set X} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {x : X} (hx : x ∈ s) (m : ℕ) :
    HasFDerivAt (iteratedFDeriv ℝ m f) ((iteratedFDeriv ℝ (m + 1) f x).curryLeft) x := by
  have h1 : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hs.mem_nhds hx)
  have h2 := h1.differentiableAt_iteratedFDeriv (m := m)
    (by exact_mod_cast ENat.natCast_lt_top m)
  exact h2.hasFDerivAt

/-- A chain of maps `p m` on an open set, each differentiable with derivative the next one,
starting from `f`, gives a smooth `f` with `Dᵐf = p m`. -/
theorem Glu_chain {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    (hs : IsOpen s) {f : X → ℝ}
    (p : ∀ n : ℕ, X → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ)
    (h0 : ∀ x ∈ s, (p 0 x).curry0 = f x)
    (hd : ∀ m : ℕ, ∀ x ∈ s, HasFDerivAt (p m) ((p (m + 1) x).curryLeft) x) :
    ContDiffOn ℝ ∞ f s ∧ ∀ m : ℕ, ∀ x ∈ s, iteratedFDeriv ℝ m f x = p m x := by
  have hp : HasFTaylorSeriesUpToOn ∞ f (fun x n => p n x) s :=
    ⟨h0, fun m _ x hx => (hd m x hx).hasFDerivWithinAt,
      fun m _ x hx => (hd m x hx).continuousAt.continuousWithinAt⟩
  refine ⟨hp.contDiffOn, fun m x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen m hs hx]
  exact (hp.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast le_top) hs.uniqueDiffOn
    hx).symm

omit [FiniteDimensional ℝ E] in
/-- Spatial derivatives of a time slice are restrictions of the space-time derivatives within `S`
to spatial directions. -/
theorem Glu_slice {u : ℝ → E → ℝ} {S : Set (ℝ × E)} {Ω : Set E} (hS : UniqueDiffOn ℝ S)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ (fun q : ℝ × E => u q.1 q.2) S) {t : ℝ}
    (ht : ∀ z ∈ Ω, (t, z) ∈ S) (i : ℕ) {z : E} (hz : z ∈ Ω) :
    iteratedFDeriv ℝ i (u t) z =
      (iteratedFDerivWithin ℝ i (fun q : ℝ × E => u q.1 q.2) S (t, z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let g : E →ᴬ[ℝ] ℝ × E :=
    { toFun := fun z => (t, z)
      linear := LinearMap.inr ℝ ℝ E
      map_vadd' := fun p v => by simp [vadd_eq_add]
      cont := continuous_const.prodMk continuous_id }
  have hg : g.contLinear = ContinuousLinearMap.inr ℝ ℝ E := by
    ext v <;> rfl
  have h1 := ((hu.ftaylorSeriesWithin hS).comp_continuousAffineMap g).mono
    (show Ω ⊆ g ⁻¹' S from fun y hy => ht y hy)
  have h2 := h1.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := i) (by exact_mod_cast le_top)
    hΩ.uniqueDiffOn hz
  rw [iteratedFDerivWithin_of_isOpen i hΩ hz] at h2
  rw [hg] at h2
  exact h2.symm

/-- A function that is Lipschitz on `[t₀, T)` has a limit at `T⁻`. -/
theorem Glu_exists_lim {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y] {φ : ℝ → Y}
    {t₀ T L : ℝ} (ht₀ : t₀ < T)
    (h : ∀ t ∈ Ico t₀ T, ∀ s ∈ Ico t₀ T, ‖φ t - φ s‖ ≤ L * |t - s|) :
    ∃ y, Tendsto φ (𝓝[<] T) (𝓝 y) := by
  apply cauchy_map_iff_exists_tendsto.1
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  have hη : 0 < ε / (|L| + 1) := by positivity
  refine ⟨φ '' Ioo (max t₀ (T - ε / (|L| + 1))) T,
    image_mem_map (Ioo_mem_nhdsLT (max_lt ht₀ (by linarith))), ?_⟩
  rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
  have ht1 := le_max_left t₀ (T - ε / (|L| + 1))
  have ht2 := le_max_right t₀ (T - ε / (|L| + 1))
  have hts : |t - s| < ε / (|L| + 1) := by
    rw [abs_sub_lt_iff]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  rw [dist_eq_norm]
  calc ‖φ t - φ s‖ ≤ L * |t - s| :=
        h t ⟨by linarith [ht.1], ht.2⟩ s ⟨by linarith [hs.1], hs.2⟩
    _ ≤ |L| * |t - s| := mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)
    _ ≤ |L| * (ε / (|L| + 1)) := mul_le_mul_of_nonneg_left hts.le (abs_nonneg L)
    _ = ε * (|L| / (|L| + 1)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hε
    _ = ε := mul_one ε

/-- Spatial bounds on a compact set give bounds on space-time derivatives of a chart solution. -/
theorem Glu_st_bound {b : Module.Basis (Fin 2) ℝ E}
    {P : Fin 2 → Fin 2 → E → ℝ} {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E}
    (hc : CoeffHyp b P Γ Ω) {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ Ω) {k a t₀ T : ℝ} (hat₀ : a < t₀)
    {w : ℝ → E → ℝ} (hw : ChartSol b P Γ κ k Ω a T w) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω)
    (hbd : ∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Ico t₀ T, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (w t) z‖ ≤ C)
    (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ico t₀ T, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun q : ℝ × E => w q.1 q.2) (t, z)‖ ≤ M := by
  obtain ⟨r, Ψ, hΨ, hrep⟩ := jet_representation hc hκ k n
  choose C hC using hbd
  set D : ℝ := ∑ i ∈ Finset.range (r + 1), |C i| with hDdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun i _ => abs_nonneg (C i))
  have hD : ∀ t ∈ Ico t₀ T, ∀ z ∈ K, jet r (w t) z ∈ Metric.closedBall (0 : Jet E r) D := by
    intro t ht z hz
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hD0).2 (fun i => ?_)
    calc ‖jet r (w t) z i‖ = ‖iteratedFDeriv ℝ (i : ℕ) (w t) z‖ := rfl
      _ ≤ C i := hC i t ht z hz
      _ ≤ |C i| := le_abs_self _
      _ ≤ D := Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg (C j))
          (Finset.mem_range.2 i.2)
  have hfd : ∀ i : ℕ, FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin i => E) ℝ) :=
    Glu_finDim
  have hcpt : IsCompact (K ×ˢ Metric.closedBall (0 : Jet E r) D) :=
    hK.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun q : E × Jet E r => Ψ q.1 q.2)
      (K ×ˢ Metric.closedBall (0 : Jet E r) D) :=
    hΨ.continuousOn.mono (prod_mono hKΩ (subset_univ _))
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t ht z hz => ?_⟩
  rw [hrep a T w hw t ⟨by linarith [ht.1], ht.2⟩ z (hKΩ hz)]
  exact (hM (z, jet r (w t) z) ⟨hz, hD t ht z hz⟩).trans (le_max_left _ _)

omit [FiniteDimensional ℝ E] in
/-- Restriction to spatial directions does not increase norms. -/
theorem Glu_compCLM_sub_le {n : ℕ} (A B : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × E) ℝ) :
    ‖A.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ E) -
      B.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ E)‖ ≤ ‖A - B‖ := by
  have h : A.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ E) -
      B.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ E) =
      (A - B).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
    ext v; simp
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)

/-- Gluing across the slice `t = T`. -/
theorem glue_contDiffOn {f : ℝ × E → ℝ} {T ε : ℝ} {B : Set E} (hB : IsOpen B)
    (hBc : Convex ℝ B)
    (hf : ContinuousOn f (Ioo (T - ε) (T + ε) ×ˢ B))
    (hl : ContDiffOn ℝ ∞ f (Ioo (T - ε) T ×ˢ B)) (hr : ContDiffOn ℝ ∞ f (Ioo T (T + ε) ×ˢ B))
    (hg : ∀ n : ℕ, ∃ g : ℝ × E → ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × E) ℝ,
      ContinuousOn g (Ioo (T - ε) (T + ε) ×ˢ B) ∧
      ∀ q ∈ Ioo (T - ε) (T + ε) ×ˢ B, q.1 ≠ T → iteratedFDeriv ℝ n f q = g q) :
    ContDiffOn ℝ ∞ f (Ioo (T - ε) (T + ε) ×ˢ B) := by
  choose g hgc hgf using hg
  set U := Ioo (T - ε) (T + ε) ×ˢ B with hUdef
  have hUo : IsOpen U := isOpen_Ioo.prod hB
  -- derivative off the slice
  have hoff : ∀ m : ℕ, ∀ x ∈ U, x.1 ≠ T → HasFDerivAt (g m) ((g (m + 1) x).curryLeft) x := by
    intro m x hx hxT
    obtain ⟨W, hWo, hxW, hWU, hWT, hfW⟩ : ∃ W : Set (ℝ × E), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
        (∀ q ∈ W, q.1 ≠ T) ∧ ContDiffOn ℝ ∞ f W := by
      rcases lt_or_gt_of_ne hxT with h | h
      · refine ⟨Ioo (T - ε) T ×ˢ B, isOpen_Ioo.prod hB, ⟨⟨hx.1.1, h⟩, hx.2⟩,
          prod_mono (Ioo_subset_Ioo_right (by linarith [hx.1.1, hx.1.2])) le_rfl,
          fun q hq => ne_of_lt hq.1.2, hl⟩
      · refine ⟨Ioo T (T + ε) ×ˢ B, isOpen_Ioo.prod hB, ⟨⟨h, hx.1.2⟩, hx.2⟩,
          prod_mono (Ioo_subset_Ioo_left (by linarith [hx.1.1, hx.1.2])) le_rfl,
          fun q hq => ne_of_gt hq.1.1, hr⟩
    have h1 := Glu_hasFDerivAt_iteratedFDeriv hWo hfW hxW m
    have h2 : g m =ᶠ[𝓝 x] iteratedFDeriv ℝ m f := by
      filter_upwards [hWo.mem_nhds hxW] with q hq
      exact (hgf m q (hWU hq) (hWT q hq)).symm
    rw [← hgf (m + 1) x hx hxT]
    exact h1.congr_of_eventuallyEq h2
  -- derivative on the slice
  have hon : ∀ m : ℕ, ∀ x ∈ U, x.1 = T → HasFDerivAt (g m) ((g (m + 1) x).curryLeft) x := by
    intro m x hx hxT
    have hxU := hx
    obtain ⟨⟨h1, h2⟩, hxB⟩ := hx
    have hε : 0 < ε := by linarith
    obtain ⟨ρ, hρ, hρB⟩ : ∃ ρ > 0, Metric.closedBall x.2 ρ ⊆ B := by
      obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 hB x.2 hxB
      exact ⟨ρ / 2, half_pos hρ, (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρB⟩
    have key : ∀ s : Set (ℝ × E), IsOpen s → Convex ℝ s → closure s ⊆ U →
        (∀ q ∈ s, q.1 ≠ T) →
        HasFDerivWithinAt (g m) ((g (m + 1) x).curryLeft) (closure s) x := by
      intro s hso hsc hsU hsT
      have hsU' : s ⊆ U := subset_closure.trans hsU
      apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      · intro y hy
        exact (hoff m y (hsU' hy) (hsT y hy)).differentiableAt.differentiableWithinAt
      · exact hsc
      · exact hso
      · intro y hy
        exact ((hgc m) y (hsU hy)).mono hsU'
      · have hT : Tendsto (fun y => (g (m + 1) y).curryLeft) (𝓝[s] x)
            (𝓝 ((g (m + 1) x).curryLeft)) :=
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℝ).continuous.tendsto
            _).comp (((hgc (m + 1)) x hxU).mono hsU').tendsto
        refine hT.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hoff m y (hsU' hy) (hsT y hy)).fderiv.symm
    have hcl : ∀ a b : ℝ, a < b → closure (Ioo a b ×ˢ Metric.ball x.2 ρ) =
        Icc a b ×ˢ Metric.closedBall x.2 ρ := by
      intro a b hab
      rw [closure_prod_eq, closure_Ioo hab.ne, closure_ball _ hρ.ne']
    have hL := key (Ioo (T - ε / 2) T ×ˢ Metric.ball x.2 ρ) (isOpen_Ioo.prod Metric.isOpen_ball)
      ((convex_Ioo _ _).prod (convex_ball _ _))
      (by
        rw [hcl _ _ (by linarith)]
        exact prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) hρB)
      (fun q hq => ne_of_lt hq.1.2)
    have hR := key (Ioo T (T + ε / 2) ×ˢ Metric.ball x.2 ρ) (isOpen_Ioo.prod Metric.isOpen_ball)
      ((convex_Ioo _ _).prod (convex_ball _ _))
      (by
        rw [hcl _ _ (by linarith)]
        exact prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) hρB)
      (fun q hq => ne_of_gt hq.1.1)
    refine (hL.union hR).hasFDerivAt ?_
    rw [hcl _ _ (by linarith), hcl _ _ (by linarith)]
    have hxe : x = (x.1, x.2) := rfl
    have hn : Ioo (T - ε / 2) (T + ε / 2) ×ˢ Metric.ball x.2 ρ ∈ 𝓝 x := by
      rw [hxe]
      exact prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Metric.ball_mem_nhds _ hρ)
    refine mem_of_superset hn ?_
    rintro ⟨q1, q2⟩ ⟨⟨hq1, hq2⟩, hq3⟩
    rcases le_total q1 T with h | h
    · exact Or.inl ⟨⟨hq1.le, h⟩, Metric.ball_subset_closedBall hq3⟩
    · exact Or.inr ⟨⟨h, hq2.le⟩, Metric.ball_subset_closedBall hq3⟩
  -- the zeroth term
  have hzero : ∀ x ∈ U, (g 0 x).curry0 = f x := by
    have hc0 : ContinuousOn (fun x => (g 0 x).curry0) U :=
      (continuousMultilinearCurryFin0 ℝ (ℝ × E) ℝ).continuous.comp_continuousOn (hgc 0)
    have heq : EqOn (fun x => (g 0 x).curry0) f (U ∩ {q | q.1 ≠ T}) := by
      intro x hx
      simp only
      rw [← hgf 0 x hx.1 hx.2, ContinuousMultilinearMap.curry0_apply, iteratedFDeriv_zero_apply]
    have hsub : U ⊆ closure (U ∩ {q | q.1 ≠ T}) := by
      intro x hx
      by_cases hxT : x.1 = T
      · have hxe : x = (T, x.2) := Prod.ext hxT rfl
        have ht : Tendsto (fun s : ℝ => (s, x.2)) (𝓝[<] T) (𝓝 x) := by
          rw [hxe]
          exact ((continuous_id.prodMk continuous_const).tendsto T).mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto ht ?_
        have hε : T - ε < T := by linarith [hx.1.1, hx.1.2]
        filter_upwards [Ioo_mem_nhdsLT hε] with s hs
        exact ⟨⟨⟨hs.1, by linarith [hs.2, hx.1.2]⟩, hx.2⟩, ne_of_lt hs.2⟩
      · exact subset_closure ⟨hx, hxT⟩
    exact heq.of_subset_closure hc0 hf inter_subset_left hsub
  exact (Glu_chain hUo (fun n x => g n x) hzero (fun m x hx => by
    by_cases hxT : x.1 = T
    · exact hon m x hx hxT
    · exact hoff m x hx hxT)).1

/-- Terminal limit: bounds on all spatial derivatives on `[t₀, T) × closedBall z₀ R` give a smooth
limit profile `ψ` on `ball z₀ R`, with joint convergence of all spatial jets. -/
theorem terminal_limit {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ Ω) {k a t₀ T : ℝ} (hat₀ : a < t₀) (ht₀T : t₀ < T)
    {w : ℝ → E → ℝ} (hw : ChartSol b P Γ κ k Ω a T w)
    {z₀ : E} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall z₀ R ⊆ Ω)
    (hbd : ∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R,
      ‖iteratedFDeriv ℝ m (w t) z‖ ≤ C) :
    ∃ ψ : E → ℝ, ContDiffOn ℝ ∞ ψ (Metric.ball z₀ R) ∧
      (∀ z ∈ Metric.ball z₀ R, Tendsto (fun t => w t z) (𝓝[<] T) (𝓝 (ψ z))) ∧
      ∀ r : ℕ, ∀ z ∈ Metric.ball z₀ R,
        Tendsto (fun q : ℝ × E => jet r (w q.1) q.2) (𝓝[Iio T ×ˢ univ] (T, z))
          (𝓝 (jet r ψ z)) := by
  have hΩ : IsOpen Ω := hc.isOpen
  have hO : IsOpen (Ioo a T ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have hU : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) (Ioo a T ×ˢ Ω) := hw.1
  have hcB : IsCompact (Metric.closedBall z₀ R) := isCompact_closedBall z₀ R
  have haT : a < T := hat₀.trans ht₀T
  -- smoothness of the time slices
  have hwt : ∀ t ∈ Ioo a T, ContDiffOn ℝ ∞ (w t) Ω := fun t ht =>
    hU.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun z hz => ⟨ht, hz⟩)
  -- bounds on space-time derivatives
  choose M hM0 hM using fun n : ℕ => Glu_st_bound hc hκ hat₀ hw hcB hball hbd n
  -- spatial derivatives as restrictions of space-time derivatives
  have hsl : ∀ i : ℕ, ∀ t ∈ Ioo a T, ∀ z ∈ Ω, iteratedFDeriv ℝ i (w t) z =
      (iteratedFDeriv ℝ i (fun q : ℝ × E => w q.1 q.2) (t, z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
    intro i t ht z hz
    rw [Glu_slice hO.uniqueDiffOn hΩ hU (fun y hy => ⟨ht, hy⟩) i hz,
      iteratedFDerivWithin_of_isOpen i hO ⟨ht, hz⟩]
  -- Lipschitz bounds
  have hK : Convex ℝ (Ico t₀ T ×ˢ Metric.closedBall z₀ R) :=
    (convex_Ico _ _).prod (convex_closedBall _ _)
  have hKO : Ico t₀ T ×ˢ Metric.closedBall z₀ R ⊆ Ioo a T ×ˢ Ω :=
    fun q hq => ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hball hq.2⟩
  have hlip : ∀ i : ℕ, ∀ t ∈ Ico t₀ T, ∀ s ∈ Ico t₀ T, ∀ y ∈ Metric.closedBall z₀ R,
      ∀ z ∈ Metric.closedBall z₀ R,
      ‖iteratedFDeriv ℝ i (w t) y - iteratedFDeriv ℝ i (w s) z‖ ≤
        M (i + 1) * (|t - s| + ‖y - z‖) := by
    intro i t ht s hs y hy z hz
    rw [hsl i t ⟨by linarith [ht.1], ht.2⟩ y (hball hy),
      hsl i s ⟨by linarith [hs.1], hs.2⟩ z (hball hz)]
    have h1 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := iteratedFDeriv ℝ i (fun q : ℝ × E => w q.1 q.2))
      (f' := fun q => (iteratedFDeriv ℝ (i + 1) (fun q : ℝ × E => w q.1 q.2) q).curryLeft)
      (fun q hq => (Glu_hasFDerivAt_iteratedFDeriv hO hU (hKO hq) i).hasFDerivWithinAt)
      (fun q hq => by
        rw [ContinuousMultilinearMap.curryLeft_norm]; exact hM (i + 1) q.1 hq.1 q.2 hq.2)
      hK (show ((s, z) : ℝ × E) ∈ Ico t₀ T ×ˢ Metric.closedBall z₀ R from ⟨hs, hz⟩)
      (show ((t, y) : ℝ × E) ∈ Ico t₀ T ×ˢ Metric.closedBall z₀ R from ⟨ht, hy⟩)
    have h2 : ‖((t, y) : ℝ × E) - (s, z)‖ ≤ |t - s| + ‖y - z‖ := by
      rw [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
    calc _ ≤ _ := Glu_compCLM_sub_le _ _
      _ ≤ M (i + 1) * ‖((t, y) : ℝ × E) - (s, z)‖ := h1
      _ ≤ M (i + 1) * (|t - s| + ‖y - z‖) := mul_le_mul_of_nonneg_left h2 (hM0 (i + 1))
  -- limits at the terminal time
  have hex : ∀ i : ℕ, ∀ z ∈ Metric.closedBall z₀ R, ∃ G,
      Tendsto (fun t => iteratedFDeriv ℝ i (w t) z) (𝓝[<] T) (𝓝 G) := by
    intro i z hz
    exact Glu_exists_lim ht₀T (L := M (i + 1))
      (fun t ht s hs => by simpa using hlip i t ht s hs z hz z hz)
  choose! G hG using hex
  -- the main estimate
  have hest : ∀ i : ℕ, ∀ t ∈ Ico t₀ T, ∀ y ∈ Metric.closedBall z₀ R,
      ∀ z ∈ Metric.closedBall z₀ R,
      ‖iteratedFDeriv ℝ i (w t) y - G i z‖ ≤ M (i + 1) * (|t - T| + ‖y - z‖) := by
    intro i t ht y hy z hz
    have h1 : Tendsto (fun s => ‖iteratedFDeriv ℝ i (w t) y - iteratedFDeriv ℝ i (w s) z‖)
        (𝓝[<] T) (𝓝 ‖iteratedFDeriv ℝ i (w t) y - G i z‖) :=
      (tendsto_const_nhds.sub (hG i z hz)).norm
    have h2 : Tendsto (fun s : ℝ => M (i + 1) * (|t - s| + ‖y - z‖)) (𝓝[<] T)
        (𝓝 (M (i + 1) * (|t - T| + ‖y - z‖))) := by
      have : Continuous (fun s : ℝ => M (i + 1) * (|t - s| + ‖y - z‖)) := by fun_prop
      exact (this.tendsto T).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀T] with s hs
    exact hlip i t ht s ⟨hs.1.le, hs.2⟩ y hy z hz
  -- derivatives of the limits
  have hderiv : ∀ i : ℕ, ∀ z ∈ Metric.ball z₀ R,
      HasFDerivAt (G i) ((G (i + 1) z).curryLeft) z := by
    intro i z hz
    have hzΩ : z ∈ Ω := hball (Metric.ball_subset_closedBall hz)
    have hbn : Metric.ball z₀ R ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[<] T) (g := G i)
      (g' := fun y => (G (i + 1) y).curryLeft) (x := z)
      (f := fun t y => iteratedFDeriv ℝ i (w t) y)
      (f' := fun t y => (iteratedFDeriv ℝ (i + 1) (w t) y).curryLeft) ?_ ?_ ?_
    · rw [Metric.tendstoUniformlyOnFilter_iff]
      intro ε hε
      have hη : 0 < ε / (M (i + 1 + 1) + 1) := by have := hM0 (i + 1 + 1); positivity
      filter_upwards [prod_mem_prod (Ioo_mem_nhdsLT (max_lt ht₀T
        (show T - ε / (M (i + 1 + 1) + 1) < T by linarith))) hbn] with q hq
      obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
      have hm1 := le_max_left t₀ (T - ε / (M (i + 1 + 1) + 1))
      have hm2 := le_max_right t₀ (T - ε / (M (i + 1 + 1) + 1))
      have hqT : |q.1 - T| < ε / (M (i + 1 + 1) + 1) := by
        rw [abs_sub_lt_iff]; constructor <;> linarith
      have he := hest (i + 1) q.1 ⟨by linarith, hq2⟩ q.2 (Metric.ball_subset_closedBall hq3)
        q.2 (Metric.ball_subset_closedBall hq3)
      rw [sub_self, norm_zero, add_zero] at he
      have hd : dist ((G (i + 1) q.2).curryLeft)
          ((iteratedFDeriv ℝ (i + 1) (w q.1) q.2).curryLeft) =
          dist (G (i + 1) q.2) (iteratedFDeriv ℝ (i + 1) (w q.1) q.2) :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) ℝ).dist_map _ _
      show dist ((G (i + 1) q.2).curryLeft)
          ((iteratedFDeriv ℝ (i + 1) (w q.1) q.2).curryLeft) < ε
      rw [hd, dist_comm, dist_eq_norm]
      have hM1 := hM0 (i + 1 + 1)
      calc _ ≤ M (i + 1 + 1) * |q.1 - T| := he
        _ ≤ M (i + 1 + 1) * (ε / (M (i + 1 + 1) + 1)) :=
          mul_le_mul_of_nonneg_left hqT.le hM1
        _ = ε * (M (i + 1 + 1) / (M (i + 1 + 1) + 1)) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hε
        _ = ε := mul_one ε
    · filter_upwards [prod_mem_prod (Ioo_mem_nhdsLT haT) (hΩ.mem_nhds hzΩ)] with q hq
      exact Glu_hasFDerivAt_iteratedFDeriv hΩ (hwt q.1 hq.1) hq.2 i
    · filter_upwards [hbn] with y hy
      exact hG i y (Metric.ball_subset_closedBall hy)
  -- the limit profile
  obtain ⟨hψ, hψd⟩ := Glu_chain Metric.isOpen_ball (f := fun z => (G 0 z).curry0) G
    (fun x _ => rfl) hderiv
  refine ⟨fun z => (G 0 z).curry0, hψ, ?_, ?_⟩
  · intro z hz
    have h1 := ((continuousMultilinearCurryFin0 ℝ E ℝ).continuous.tendsto _).comp
      (hG 0 z (Metric.ball_subset_closedBall hz))
    refine h1.congr (fun t => ?_)
    simp [iteratedFDeriv_zero_apply]
  · intro r z hz
    refine tendsto_pi_nhds.2 fun i => ?_
    show Tendsto (fun q : ℝ × E => iteratedFDeriv ℝ (i : ℕ) (w q.1) q.2) _
      (𝓝 (iteratedFDeriv ℝ (i : ℕ) (fun z => (G 0 z).curry0) z))
    rw [hψd i z hz, tendsto_iff_norm_sub_tendsto_zero]
    have hc : Continuous (fun q : ℝ × E => M ((i : ℕ) + 1) * (|q.1 - T| + ‖q.2 - z‖)) := by
      fun_prop
    have h0 : Tendsto (fun q : ℝ × E => M ((i : ℕ) + 1) * (|q.1 - T| + ‖q.2 - z‖))
        (𝓝[Iio T ×ˢ univ] (T, z)) (𝓝 0) := by
      have h := hc.tendsto (T, z)
      simp only [sub_self, abs_zero, norm_zero, add_zero, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    have hn : Ioi t₀ ×ˢ Metric.ball z₀ R ∈ 𝓝 ((T, z) : ℝ × E) :=
      prod_mem_nhds (Ioi_mem_nhds ht₀T) (Metric.isOpen_ball.mem_nhds hz)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with q hq1 hq2
    exact hest i q.1 ⟨hq2.1.le, hq1.1⟩ q.2 (Metric.ball_subset_closedBall hq2.2) z
      (Metric.ball_subset_closedBall hz)

/-- Spatial jets of a function that is smooth up to the initial time are continuous up to it. -/
theorem jet_continuousOn_of_within {u : ℝ → E → ℝ} {τ : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ ∞ (fun q : ℝ × E => u q.1 q.2) (Ico 0 τ ×ˢ Ω)) (r : ℕ) :
    ContinuousOn (fun q : ℝ × E => jet r (u q.1) q.2) (Ico 0 τ ×ˢ Ω) := by
  have hS : UniqueDiffOn ℝ (Ico 0 τ ×ˢ Ω) := (uniqueDiffOn_Ico 0 τ).prod hΩ.uniqueDiffOn
  refine continuousOn_pi.2 fun i => ?_
  have hc : ContinuousOn (fun q : ℝ × E =>
      (iteratedFDerivWithin ℝ i (fun q : ℝ × E => u q.1 q.2) (Ico 0 τ ×ˢ Ω) q).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E)) (Ico 0 τ ×ˢ Ω) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin i => ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn
      (hu.continuousOn_iteratedFDerivWithin (by simp) hS)
  refine hc.congr fun q hq => ?_
  exact Glu_slice hS hΩ hu (fun z hz => ⟨hq.1, hz⟩) i hq.2

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
