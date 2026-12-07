import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.RiemannMappingTheorem.Montel
import Submission.LeanPool.RiemannMappingTheorem.Hurwitz

/-!
# The end of a strip under an injective equivariant map

Let `χ` be injective holomorphic and bounded on a connected open set `S` invariant under
`ζ ↦ ζ ± 1`, with `F ∘ χ = χ ∘ (· + 1)` for a continuous `F` with finitely many fixed points. Then
`χ (ζ - k) → P` locally uniformly on `S` as `k → ∞`, for a fixed point `P` of `F` (`strip_end`).

Proof: the maps `ζ ↦ χ (ζ - k)` form a normal family (Montel, `LeanPool`). A limit along any
ultrafilter is injective or constant (Hurwitz, `LeanPool`); an injective limit would make
infinitely many of the maps, with pairwise disjoint images, take one common value
(`mem_image_of_close_to_injOn`), so every limit is a constant, fixed by `F`. Consecutive values at
a base point then become close, the possible limits form a finite set, so the values converge.
-/

open Set Filter Topology Function Metric UniformConvergence

namespace Submission.Obl.attachment_periodic_access_height

/-- A holomorphic map uniformly close to `φ` on a closed disc, injective on the open disc, takes
the value `φ ζ₀` there, provided `φ` stays away from `φ ζ₀` on the boundary circle. -/
lemma mem_image_of_close_to_injOn {φ g : ℂ → ℂ} {ζ₀ : ℂ} {r m : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall ζ₀ r)) (hgi : InjOn g (ball ζ₀ r))
    (hm : ∀ u ∈ sphere ζ₀ r, m ≤ ‖φ u - φ ζ₀‖)
    (hclose : ∀ u ∈ closedBall ζ₀ r, ‖g u - φ u‖ < m / 3) :
    ∃ u ∈ ball ζ₀ r, g u = φ ζ₀ := by
  have hm0 : 0 < m := by
    have := hclose ζ₀ (mem_closedBall_self hr.le)
    linarith [norm_nonneg (g ζ₀ - φ ζ₀)]
  set T : Set ℂ := ball (φ ζ₀) (m / 3) with hT
  -- the image of the open disc is open
  have hopen : IsOpen (g '' ball ζ₀ r) := by
    have han : AnalyticOnNhd ℂ g (ball ζ₀ r) :=
      (hg.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball ζ₀ r).isPreconnected with ⟨w, hw⟩ | h
    · exfalso
      have h1 : ζ₀ ∈ ball ζ₀ r := mem_ball_self hr
      have h2 : ζ₀ + ((r / 2 : ℝ) : ℂ) ∈ ball ζ₀ r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        linarith
      have := hgi h1 h2 (by rw [hw _ h1, hw _ h2])
      have h3 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -this
      have h4 : (r / 2 : ℝ) = 0 := by exact_mod_cast h3
      linarith
    · exact h _ subset_rfl isOpen_ball
  -- points of `T` in the closure of the image are in the image
  have hclosed : ∀ y ∈ T, y ∈ closure (g '' ball ζ₀ r) → y ∈ g '' ball ζ₀ r := by
    intro y hy hcl
    have hcpt : IsCompact (g '' closedBall ζ₀ r) :=
      (isCompact_closedBall ζ₀ r).image_of_continuousOn hg.continuousOn
    have hy' : y ∈ g '' closedBall ζ₀ r :=
      (hcpt.isClosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall)) hcl
    obtain ⟨u, hu, rfl⟩ := hy'
    by_cases hub : u ∈ ball ζ₀ r
    · exact ⟨u, hub, rfl⟩
    · exfalso
      have hus : u ∈ sphere ζ₀ r := by
        rw [mem_sphere]
        rw [mem_closedBall] at hu
        rw [mem_ball, not_lt] at hub
        exact le_antisymm hu hub
      have h1 := hm u hus
      have h2 := hclose u hu
      rw [hT, mem_ball, dist_eq_norm] at hy
      have h3 : ‖φ u - φ ζ₀‖ ≤ ‖g u - φ ζ₀‖ + ‖g u - φ u‖ := by
        calc ‖φ u - φ ζ₀‖ = ‖(g u - φ ζ₀) - (g u - φ u)‖ := by ring_nf
          _ ≤ ‖g u - φ ζ₀‖ + ‖g u - φ u‖ := norm_sub_le _ _
      linarith
  have hsub : T ⊆ g '' ball ζ₀ r ∪ (closure (g '' ball ζ₀ r))ᶜ := by
    intro y hy
    by_cases h : y ∈ closure (g '' ball ζ₀ r)
    · exact Or.inl (hclosed y hy h)
    · exact Or.inr h
  have hdisj : T ∩ (g '' ball ζ₀ r ∩ (closure (g '' ball ζ₀ r))ᶜ) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
    intro _ h1
    exact subset_closure h1
  have hg0 : g ζ₀ ∈ T ∩ g '' ball ζ₀ r := by
    refine ⟨?_, ζ₀, mem_ball_self hr, rfl⟩
    rw [hT, mem_ball, dist_eq_norm]
    exact hclose ζ₀ (mem_closedBall_self hr.le)
  have hcT : φ ζ₀ ∈ T := mem_ball_self (by positivity)
  rcases isPreconnected_iff_subset_of_disjoint.mp (convex_ball (φ ζ₀) (m / 3)).isPreconnected
    _ _ hopen isClosed_closure.isOpen_compl hsub hdisj with h | h
  · obtain ⟨u, hu, hgu⟩ := h hcT
    exact ⟨u, hu, hgu⟩
  · exact absurd (subset_closure hg0.2) (h hg0.1)

/-- Sets of an ultrafilter finer than `atTop` contain arbitrarily large numbers. -/
lemma exists_ge_of_mem_ultrafilter {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {E : Set ℕ} (hE : E ∈ U) (N : ℕ) : ∃ k ∈ E, N ≤ k := by
  have h1 : {k : ℕ | N ≤ k} ∈ (U : Filter ℕ) := hU (mem_atTop N)
  obtain ⟨k, hk1, hk2⟩ := U.nonempty_of_mem (inter_mem hE h1)
  exact ⟨k, hk1, hk2⟩

/-- A finite set of positive reals has a positive lower bound. -/
lemma exists_pos_le_of_finite {D : Set ℝ} (hD : D.Finite) (hpos : ∀ d ∈ D, 0 < d) :
    ∃ δ > 0, ∀ d ∈ D, δ ≤ d := by
  induction D, hD using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun d hd => absurd hd (Set.notMem_empty d)⟩
  | @insert d₀ D _ _ ih =>
    obtain ⟨δ, hδ, hδD⟩ := ih (fun d hd => hpos d (Set.mem_insert_of_mem _ hd))
    refine ⟨min δ d₀, lt_min hδ (hpos d₀ (Set.mem_insert _ _)), fun d hd => ?_⟩
    rcases Set.mem_insert_iff.mp hd with h | h
    · rw [h]; exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδD d h)

/-- **Small steps and finitely many cluster points force convergence.** -/
lemma tendsto_of_small_steps {a : ℕ → ℂ} {B : ℝ} (hb : ∀ k, ‖a k‖ ≤ B)
    (hsteps : ∀ ε > 0, ∀ᶠ k in atTop, ‖a (k + 1) - a k‖ < ε)
    {Fx : Set ℂ} (hF : Fx.Finite) (hcl : ∀ y, MapClusterPt y atTop a → y ∈ Fx) :
    ∃ P ∈ Fx, Tendsto a atTop (𝓝 P) := by
  -- separation of the finitely many limits
  set D : Set ℝ := (fun pq : ℂ × ℂ => dist pq.1 pq.2) '' {pq | pq.1 ∈ Fx ∧ pq.2 ∈ Fx ∧ pq.1 ≠ pq.2}
    with hD
  have hDf : D.Finite := ((hF.prod hF).subset fun pq (hpq : pq ∈ {pq : ℂ × ℂ | pq.1 ∈ Fx ∧ pq.2 ∈ Fx ∧ pq.1 ≠ pq.2}) =>
    ⟨hpq.1, hpq.2.1⟩).image _
  obtain ⟨δ₃, hδ₃, hδ₃D⟩ := exists_pos_le_of_finite hDf (by
    rintro _ ⟨pq, hpq, rfl⟩
    exact dist_pos.mpr hpq.2.2)
  set δ : ℝ := δ₃ / 3 with hδ
  have hδpos : 0 < δ := by positivity
  have hsep : ∀ p ∈ Fx, ∀ q ∈ Fx, p ≠ q → 3 * δ ≤ dist p q := by
    intro p hp q hq hpq
    have := hδ₃D _ ⟨(p, q), ⟨hp, hq, hpq⟩, rfl⟩
    rw [hδ]; linarith
  -- eventually close to the finite set
  set V : Set ℂ := ⋃ p ∈ Fx, ball p δ with hV
  have hnear : ∀ᶠ k in atTop, a k ∈ V := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hcpt : IsCompact (closedBall (0 : ℂ) B \ V) :=
      (isCompact_closedBall 0 B).diff (isOpen_biUnion fun _ _ => isOpen_ball)
    have hfr : ∃ᶠ k in atTop, a k ∈ closedBall (0 : ℂ) B \ V := by
      refine hcon.mono fun k hk => ⟨?_, hk⟩
      rw [mem_closedBall, dist_zero_right]
      exact hb k
    obtain ⟨y, ⟨-, hyV⟩, hy⟩ := hcpt.exists_mapClusterPt_of_frequently hfr
    exact hyV (mem_biUnion (hcl y hy) (mem_ball_self hδpos))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnear.and (hsteps δ hδpos))
  have hpick : ∀ k ≥ N, ∃ p ∈ Fx, dist (a k) p < δ := by
    intro k hk
    have := (hN k hk).1
    rw [hV, mem_iUnion₂] at this
    obtain ⟨p, hp, hpk⟩ := this
    exact ⟨p, hp, hpk⟩
  obtain ⟨P, hP, hPN⟩ := hpick N le_rfl
  -- the nearest limit never changes
  have hstay : ∀ k ≥ N, dist (a k) P < δ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hPN
    | succ k hk ih =>
      obtain ⟨q, hq, hqk⟩ := hpick (k + 1) (by omega)
      have hstep := (hN k hk).2
      by_cases hqP : q = P
      · rw [← hqP]; exact hqk
      · exfalso
        have h1 := hsep q hq P hP hqP
        have h2 : dist q P ≤ dist q (a (k + 1)) + dist (a (k + 1)) (a k) + dist (a k) P := by
          calc dist q P ≤ dist q (a (k + 1)) + dist (a (k + 1)) P := dist_triangle _ _ _
            _ ≤ dist q (a (k + 1)) + (dist (a (k + 1)) (a k) + dist (a k) P) := by
              gcongr; exact dist_triangle _ _ _
            _ = _ := by ring
        have e1 : dist q (a (k + 1)) = dist (a (k + 1)) q := dist_comm _ _
        have e2 : dist (a (k + 1)) (a k) = ‖a (k + 1) - a k‖ := dist_eq_norm _ _
        linarith
  refine ⟨P, hP, ?_⟩
  apply (isCompact_closedBall P δ).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [eventually_ge_atTop N] with k hk
    exact mem_closedBall.mpr (hstay k hk).le
  · intro y hy hcly
    by_contra hyP
    have h1 := hsep y (hcl y hcly) P hP hyP
    rw [mem_closedBall] at hy
    linarith

/-- **The end of the strip.** -/
theorem strip_end {S : Set ℂ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hSl : ∀ ζ ∈ S, ζ - 1 ∈ S) (hSr : ∀ ζ ∈ S, ζ + 1 ∈ S) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ S)
    {χ : ℂ → ℂ} (hχd : DifferentiableOn ℂ χ S) (hχi : InjOn χ S) {B : ℝ}
    (hχB : MapsTo χ S (closedBall 0 B)) {F : ℂ → ℂ} (hFc : Continuous F)
    (hχF : ∀ ζ ∈ S, F (χ ζ) = χ (ζ + 1)) (hfix : {w : ℂ | F w = w}.Finite) :
    ∃ P : ℂ, F P = P ∧
      TendstoLocallyUniformlyOn (fun (k : ℕ) (ζ : ℂ) => χ (ζ - k)) (fun _ => P) atTop S := by
  have hSk : ∀ (k : ℕ), ∀ ζ ∈ S, ζ - k ∈ S := by
    intro k
    induction k with
    | zero => intro ζ hζ; simpa using hζ
    | succ k ih =>
      intro ζ hζ
      have := hSl _ (ih ζ hζ)
      push_cast
      rwa [sub_add_eq_sub_sub]
  have hGd : ∀ k : ℕ, DifferentiableOn ℂ (fun ζ => χ (ζ - k)) S := fun k =>
    hχd.comp (differentiableOn_id.sub_const _) (fun ζ hζ => hSk k ζ hζ)
  have hGi : ∀ k : ℕ, InjOn (fun ζ => χ (ζ - k)) S := fun k ζ hζ ζ' hζ' he =>
    sub_left_injective (hχi (hSk k ζ hζ) (hSk k ζ' hζ') he)
  set gF : ℕ → ℂ → ℂ := fun k ζ => χ (ζ - k) with hgF
  set G : ℕ → 𝓒 S := fun k => UniformOnFun.ofFun (compacts S) (gF k) with hGdef
  set K : Set (𝓒 S) := 𝓑 S (fun _ => closedBall (0 : ℂ) B) with hK
  have hKc : IsCompact K := isCompact_𝓑 hSo (fun _ _ => isCompact_closedBall 0 B)
  have hGK : ∀ k, G k ∈ K := by
    intro k
    rw [hK, 𝓑_const]
    exact ⟨hGd k, fun ζ hζ => hχB (hSk k ζ hζ)⟩
  -- every ultrafilter makes `G` converge
  have hconv : ∀ U : Ultrafilter ℕ, ∃ φ : 𝓒 S, Tendsto G U (𝓝 φ) := by
    intro U
    obtain ⟨φ, -, hφ⟩ := hKc.ultrafilter_le_nhds (U.map G)
      (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Filter.univ_mem' hGK)
    exact ⟨φ, hφ⟩
  have hlocal : ∀ (U : Ultrafilter ℕ) (φ : 𝓒 S), Tendsto G U (𝓝 φ) →
      TendstoLocallyUniformlyOn gF (UniformOnFun.toFun (compacts S) φ) U S :=
    fun U φ hφ => (tendsto_𝓒_iff hSo).mp hφ
  -- Claim A: limits along ultrafilters finer than `atTop` are fixed constants
  have claimA : ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop → ∀ φ : 𝓒 S,
      Tendsto G U (𝓝 φ) → ∃ w : ℂ, (∀ ζ ∈ S, UniformOnFun.toFun (compacts S) φ ζ = w) ∧
        F w = w := by
    intro U hU φ hφ
    set φf : ℂ → ℂ := UniformOnFun.toFun (compacts S) φ with hφf
    have hloc : TendstoLocallyUniformlyOn gF φf U S := hlocal U φ hφ
    have hcases := hurwitz_inj (p := (U : Filter ℕ)) hSo hSc
      (Filter.Eventually.of_forall hGd) hloc (Filter.Frequently.of_forall hGi)
    obtain ⟨w, hw⟩ : ∃ w : ℂ, ∀ ζ ∈ S, φf ζ = w := by
      rcases hcases with h | hinj
      · exact h
      · exfalso
        obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hSo ζ₀ hζ₀
        set r' : ℝ := r / 2 with hr'
        have hr'pos : 0 < r' := by positivity
        have hcb : closedBall ζ₀ r' ⊆ S :=
          (closedBall_subset_ball (by linarith : r' < r)).trans hrS
        have hφd : DifferentiableOn ℂ φf S := hloc.differentiableOn
          (Filter.Eventually.of_forall hGd) hSo
        have hsphS : sphere ζ₀ r' ⊆ S := sphere_subset_closedBall.trans hcb
        obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere ζ₀ r').exists_isMinOn
          (NormedSpace.sphere_nonempty.mpr hr'pos.le)
          ((continuous_norm.comp_continuousOn
            ((hφd.continuousOn.mono hsphS).sub continuousOn_const)))
        set m : ℝ := ‖φf u₀ - φf ζ₀‖ with hm
        have hmpos : 0 < m := by
          rw [hm, norm_pos_iff, sub_ne_zero]
          intro he
          have := hinj (hsphS hu₀) hζ₀ he
          rw [this, mem_sphere, dist_self] at hu₀
          linarith
        have hmle : ∀ u ∈ sphere ζ₀ r', m ≤ ‖φf u - φf ζ₀‖ := fun u hu => hmin hu
        have hunif := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hSo).mp hloc)
          (closedBall ζ₀ r') hcb (isCompact_closedBall _ _)
        have hE := Metric.tendstoUniformlyOn_iff.mp hunif (m / 3) (by positivity)
        obtain ⟨k₁, hk₁, -⟩ := exists_ge_of_mem_ultrafilter hU hE 0
        obtain ⟨k₂, hk₂, hk₂ge⟩ := exists_ge_of_mem_ultrafilter hU hE (k₁ + ⌈2 * r'⌉₊ + 1)
        have hcover : ∀ k : ℕ, (∀ u ∈ closedBall ζ₀ r', dist (φf u) (gF k u) < m / 3) →
            ∃ u ∈ ball ζ₀ r', χ (u - k) = φf ζ₀ := by
          intro k hk
          refine mem_image_of_close_to_injOn hr'pos ((hGd k).mono hcb)
            ((hGi k).mono (ball_subset_closedBall.trans hcb)) hmle (fun u hu => ?_)
          have := hk u hu
          rw [dist_comm, dist_eq_norm] at this
          exact this
        obtain ⟨u₁, hu₁, he₁⟩ := hcover k₁ hk₁
        obtain ⟨u₂, hu₂, he₂⟩ := hcover k₂ hk₂
        have heq := hχi (hSk k₁ u₁ (hrS (ball_subset_ball (by linarith) hu₁)))
          (hSk k₂ u₂ (hrS (ball_subset_ball (by linarith) hu₂))) (he₁.trans he₂.symm)
        have hdiff : u₂ - u₁ = ((k₂ - k₁ : ℕ) : ℂ) := by
          rw [Nat.cast_sub (by omega)]
          linear_combination -heq
        have hnorm : ‖u₂ - u₁‖ < 2 * r' := by
          calc ‖u₂ - u₁‖ = dist u₂ u₁ := (dist_eq_norm _ _).symm
            _ ≤ dist u₂ ζ₀ + dist ζ₀ u₁ := dist_triangle _ _ _
            _ < r' + r' := by
              rw [dist_comm ζ₀]
              exact add_lt_add (mem_ball.mp hu₂) (mem_ball.mp hu₁)
            _ = 2 * r' := by ring
        rw [hdiff, Complex.norm_natCast] at hnorm
        have h1 : (2 * r' : ℝ) ≤ ⌈2 * r'⌉₊ := Nat.le_ceil _
        have h2 : ((⌈2 * r'⌉₊ + 1 : ℕ) : ℝ) ≤ ((k₂ - k₁ : ℕ) : ℝ) := by
          exact_mod_cast (by omega : ⌈2 * r'⌉₊ + 1 ≤ k₂ - k₁)
        push_cast at h2
        linarith
    refine ⟨w, hw, ?_⟩
    have h1 : Tendsto (fun k => gF k ζ₀) U (𝓝 (φf ζ₀)) := hloc.tendsto_at hζ₀
    have h2 : Tendsto (fun k => gF k (ζ₀ + 1)) U (𝓝 (φf (ζ₀ + 1))) := hloc.tendsto_at (hSr ζ₀ hζ₀)
    have h3 : ∀ k : ℕ, gF k (ζ₀ + 1) = F (gF k ζ₀) := by
      intro k
      show χ (ζ₀ + 1 - k) = F (χ (ζ₀ - k))
      rw [hχF _ (hSk k ζ₀ hζ₀)]
      ring_nf
    have h4 : Tendsto (fun k => F (gF k ζ₀)) U (𝓝 (F (φf ζ₀))) := (hFc.tendsto _).comp h1
    simp_rw [h3] at h2
    have := tendsto_nhds_unique h4 h2
    rwa [hw ζ₀ hζ₀, hw _ (hSr ζ₀ hζ₀)] at this
  -- Claim B: convergence at the base point
  set a : ℕ → ℂ := fun k => χ (ζ₀ - k) with ha
  have hab : ∀ k, ‖a k‖ ≤ B := by
    intro k
    have := hχB (hSk k ζ₀ hζ₀)
    rwa [mem_closedBall, dist_zero_right] at this
  have hcl : ∀ y, MapClusterPt y atTop a → y ∈ {w : ℂ | F w = w} := by
    intro y hy
    obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.mp hy
    obtain ⟨φ, hφ⟩ := hconv U
    obtain ⟨w, hw, hFw⟩ := claimA U hU φ hφ
    have hloc := hlocal U φ hφ
    have := tendsto_nhds_unique hUy (hloc.tendsto_at hζ₀)
    rw [this, hw ζ₀ hζ₀]
    exact hFw
  have hsteps : ∀ ε > 0, ∀ᶠ k in atTop, ‖a (k + 1) - a k‖ < ε := by
    intro ε hε
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hnb : (atTop ⊓ 𝓟 {k : ℕ | ¬ ‖a (k + 1) - a k‖ < ε}).NeBot :=
      frequently_iff_neBot.mp hcon
    set U := @Ultrafilter.of _ (atTop ⊓ 𝓟 {k : ℕ | ¬ ‖a (k + 1) - a k‖ < ε}) hnb
    have hU : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 {k : ℕ | ¬ ‖a (k + 1) - a k‖ < ε} :=
      @Ultrafilter.of_le _ _ hnb
    obtain ⟨φ, hφ⟩ := hconv U
    obtain ⟨w, hw, -⟩ := claimA U (hU.trans inf_le_left) φ hφ
    have hloc := hlocal U φ hφ
    have h1 : Tendsto a U (𝓝 w) := by
      have := hloc.tendsto_at hζ₀
      rwa [hw ζ₀ hζ₀] at this
    have h2 : Tendsto (fun k => a (k + 1)) U (𝓝 w) := by
      have := hloc.tendsto_at (hSl ζ₀ hζ₀)
      rw [hw _ (hSl ζ₀ hζ₀)] at this
      refine this.congr (fun k => ?_)
      show χ (ζ₀ - 1 - k) = χ (ζ₀ - ((k + 1 : ℕ) : ℂ))
      push_cast
      ring_nf
    have h3 : Tendsto (fun k => a (k + 1) - a k) U (𝓝 0) := by
      have := h2.sub h1
      rwa [sub_self] at this
    have h4 : ∀ᶠ k in (U : Filter ℕ), ‖a (k + 1) - a k‖ < ε := by
      have := (Metric.tendsto_nhds.mp h3) ε hε
      filter_upwards [this] with k hk
      rwa [dist_zero_right] at hk
    have h5 : ∀ᶠ k in (U : Filter ℕ), ¬ ‖a (k + 1) - a k‖ < ε :=
      hU (mem_inf_of_right (mem_principal_self _))
    obtain ⟨k, hk1, hk2⟩ := (h4.and h5).exists
    exact hk2 hk1
  obtain ⟨P, hPfix, hPlim⟩ := tendsto_of_small_steps hab hsteps hfix hcl
  refine ⟨P, hPfix, ?_⟩
  -- Claim C: locally uniform convergence
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hSo]
  intro Kc hKcS hKcc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have hnb : (atTop ⊓ 𝓟 {k : ℕ | ¬ ∀ x ∈ Kc, dist P (χ (x - k)) < ε}).NeBot :=
    frequently_iff_neBot.mp hcon
  set U := @Ultrafilter.of _ (atTop ⊓ 𝓟 {k : ℕ | ¬ ∀ x ∈ Kc, dist P (χ (x - k)) < ε}) hnb
  have hU : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 {k : ℕ | ¬ ∀ x ∈ Kc, dist P (χ (x - k)) < ε} :=
    @Ultrafilter.of_le _ _ hnb
  obtain ⟨φ, hφ⟩ := hconv U
  obtain ⟨w, hw, -⟩ := claimA U (hU.trans inf_le_left) φ hφ
  have hloc := hlocal U φ hφ
  have hwP : w = P := by
    have h1 := hloc.tendsto_at hζ₀
    rw [hw ζ₀ hζ₀] at h1
    exact tendsto_nhds_unique h1 (hPlim.mono_left (hU.trans inf_le_left))
  have hunif := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hSo).mp hloc) Kc hKcS hKcc
  have h4 := Metric.tendstoUniformlyOn_iff.mp hunif ε hε
  have h5 : ∀ᶠ k : ℕ in (U : Filter ℕ), ¬ ∀ x ∈ Kc, dist P (χ (x - (k : ℂ))) < ε :=
    hU (mem_inf_of_right (mem_principal_self _))
  obtain ⟨k, hk1, hk2⟩ := (h4.and h5).exists
  apply hk2
  intro x hx
  have := hk1 x hx
  rwa [hw x (hKcS hx), hwP] at this

end Submission.Obl.attachment_periodic_access_height
