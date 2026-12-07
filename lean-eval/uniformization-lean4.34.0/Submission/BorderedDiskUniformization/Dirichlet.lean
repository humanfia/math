import Submission.BorderedDiskUniformization.PotentialTheory

/-!
# A two-boundary Perron problem on a Riemann surface

For the Green-function construction we only need boundary data taking the value `0` on one
closed boundary component and `1` on the others.  Keeping that normalization lets us use the
checked `[0, 1]`-valued Perron principle from the Radó development directly.
-/

open Set Topology Metric Filter

namespace Submission.BorderedDiskUniformization

open Rado

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

noncomputable section

noncomputable local instance classicalPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The Perron class whose functions take values in `[0,1]` up to the boundary and vanish on
the distinguished boundary set `b`. -/
def zeroBoundaryFamily (s b : Set X) : Set (X → ℝ) :=
  {g | Rado.SurfaceSubharmonicOn g s ∧
    (∀ x ∈ closure s, g x ∈ Icc (0 : ℝ) 1) ∧
    ContinuousOn g (closure s) ∧
    ∀ x ∈ b, g x ≤ 0}

/-- The normalized two-boundary Perron envelope. -/
def zeroBoundarySolution (s b : Set X) : X → ℝ :=
  Rado.perronSup (zeroBoundaryFamily s b)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- The normalized boundary class satisfies the hypotheses of Perron's principle. -/
theorem isPerronFamily_zeroBoundaryFamily {s b : Set X} (hs : IsOpen s)
    (hbs : Disjoint b s) : Rado.IsPerronFamily (zeroBoundaryFamily s b) s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ 0, ?_⟩
    exact ⟨SurfaceSubharmonicOn.const 0 s, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
      continuousOn_const, fun _ _ ↦ le_rfl⟩
  · exact fun _ hg ↦ hg.1
  · exact fun _ hg x hx ↦ hg.2.1 x (subset_closure hx)
  · rintro g₁ ⟨h₁sub, h₁bd, h₁cont, h₁zero⟩ g₂ ⟨h₂sub, h₂bd, h₂cont, h₂zero⟩
    refine ⟨h₁sub.max h₂sub, ?_, ContinuousOn.sup h₁cont h₂cont, ?_⟩
    · intro x hx
      exact ⟨le_trans (h₁bd x hx).1 (le_max_left _ _),
        max_le (h₁bd x hx).2 (h₂bd x hx).2⟩
    · intro x hx
      exact max_le (h₁zero x hx) (h₂zero x hx)
  · rintro g ⟨hgsub, hgbd, hgcont, hgzero⟩ e c r hd
    have hDs : e.symm '' closedBall c r ⊆ s := hd.preimage_subset
    have hDclosed : IsClosed (e.symm '' closedBall c r) := hd.compact_preimage.isClosed
    have hsub' : Rado.SurfaceSubharmonicOn (Rado.surfaceReplace g e c r) s :=
      Rado.surfaceReplace_surfaceSubharmonicOn hs hgsub hd
    have hbound' : ∀ x ∈ s, Rado.surfaceReplace g e c r x ∈ Icc (0 : ℝ) 1 :=
      Rado.surfaceReplace_mem_Icc hgsub hd fun x hx ↦ hgbd x (subset_closure hx)
    refine ⟨hsub', ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxD : x ∈ e.symm '' closedBall c r
      · exact hbound' x (hDs hxD)
      · rw [Rado.surfaceReplace_eqOn_compl hxD]
        exact hgbd x hx
    · intro x hx
      by_cases hxs : x ∈ s
      · exact (hsub'.continuousOn.continuousAt (hs.mem_nhds hxs)).continuousWithinAt
      · have hxD : x ∉ e.symm '' closedBall c r := fun h ↦ hxs (hDs h)
        have heq : Rado.surfaceReplace g e c r =ᶠ[𝓝 x] g := by
          filter_upwards [hDclosed.isOpen_compl.mem_nhds hxD] with y hy
          exact Rado.surfaceReplace_eqOn_compl hy
        exact (hgcont x hx).congr_of_eventuallyEq
          (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds
    · intro x hxb
      have hxs : x ∉ s := Set.disjoint_left.mp hbs hxb
      have hxD : x ∉ e.symm '' closedBall c r := fun h ↦ hxs (hDs h)
      rw [Rado.surfaceReplace_eqOn_compl hxD]
      exact hgzero x hxb

/-- The normalized Perron envelope is harmonic in the domain. -/
theorem zeroBoundarySolution_surfaceHarmonicOn {s b : Set X} (hs : IsOpen s)
    (hbs : Disjoint b s) : Rado.SurfaceHarmonicOn (zeroBoundarySolution s b) s := by
  exact (isPerronFamily_zeroBoundaryFamily hs hbs).surfaceHarmonicOn_perronSup hs

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- The Perron envelope remains in `[0,1]` on the closure because every member of the class does. -/
theorem zeroBoundarySolution_mem_Icc {s b : Set X} {x : X} (hx : x ∈ closure s) :
    zeroBoundarySolution s b x ∈ Icc (0 : ℝ) 1 := by
  let z : X → ℝ := fun _ ↦ 0
  have hz : z ∈ zeroBoundaryFamily s b :=
    ⟨SurfaceSubharmonicOn.const 0 s, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
      continuousOn_const, fun _ _ ↦ le_rfl⟩
  constructor
  · change 0 ≤ sSup ((fun g ↦ g x) '' zeroBoundaryFamily s b)
    exact le_csSup
      ⟨1, by rintro _ ⟨g, hg, rfl⟩; exact (hg.2.1 x hx).2⟩
      ⟨z, hz, rfl⟩
  · change sSup ((fun g ↦ g x) '' zeroBoundaryFamily s b) ≤ 1
    refine csSup_le ⟨0, ⟨z, hz, rfl⟩⟩ ?_
    intro y hy
    obtain ⟨g, hg, hgy⟩ := hy
    rw [← hgy]
    exact (hg.2.1 x hx).2

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- On the distinguished boundary set, the envelope has the exact value zero. -/
theorem zeroBoundarySolution_eq_zero {s b : Set X} {x : X} (hxs : x ∈ closure s)
    (hxb : x ∈ b) : zeroBoundarySolution s b x = 0 := by
  apply le_antisymm
  · change sSup ((fun g ↦ g x) '' zeroBoundaryFamily s b) ≤ 0
    exact csSup_le ⟨0, ⟨(fun _ ↦ 0),
      ⟨SurfaceSubharmonicOn.const 0 s, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
        continuousOn_const, fun _ _ ↦ le_rfl⟩, rfl⟩⟩
      fun y hy ↦ by
        obtain ⟨g, hg, hgy⟩ := hy
        rw [← hgy]
        exact hg.2.2.2 x hxb
  · exact (zeroBoundarySolution_mem_Icc hxs).1

/-! ## Barriers and quantitative boundary estimates -/

/-- A positive superharmonic barrier for `s` at `q`, expressed using the checked surface
sub-mean notion.  The value is global only so that it can be inserted directly into the Perron
class; all analytic requirements are restricted to `s` or its closure. -/
structure SurfaceBarrier (s : Set X) (q : X) where
  value : X → ℝ
  continuousOn : ContinuousOn value (closure s)
  nonnegative : ∀ x ∈ closure s, 0 ≤ value x
  zero : value q = 0
  positive_off : ∀ x ∈ closure s, x ≠ q → 0 < value x
  neg_subharmonic : Rado.SurfaceSubharmonicOn (fun x ↦ -value x) s

namespace SurfaceBarrier

variable {s b : Set X} {q : X} (B : SurfaceBarrier s q)

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- On a compact set not containing the pole, a positive barrier admits a single multiplier
which dominates `1`. -/
theorem exists_multiplier (hC : IsCompact b) (hbq : q ∉ b) (hbs : b ⊆ closure s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ b, 1 ≤ A * B.value x := by
  rcases b.eq_empty_or_nonempty with rfl | hbne
  · exact ⟨0, le_rfl, fun x hx ↦ False.elim (notMem_empty x hx)⟩
  · obtain ⟨z, hzb, hzmin⟩ :=
      hC.exists_isMinOn hbne (B.continuousOn.mono hbs)
    have hzpos : 0 < B.value z := B.positive_off z (hbs hzb) fun hzq ↦ hbq (hzq ▸ hzb)
    refine ⟨(B.value z)⁻¹, inv_nonneg.mpr hzpos.le, ?_⟩
    intro x hxb
    calc
      1 = (B.value z)⁻¹ * B.value z := (inv_mul_cancel₀ hzpos.ne').symm
      _ ≤ (B.value z)⁻¹ * B.value x :=
        mul_le_mul_of_nonneg_left (hzmin hxb) (inv_nonneg.mpr hzpos.le)

end SurfaceBarrier

/-- The barrier lower function used at a boundary component carrying value `1`. -/
def barrierLower {s : Set X} {q : X} (B : SurfaceBarrier s q) (ε A : ℝ) (x : X) : ℝ :=
  max 0 (1 - ε - A * B.value x)

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- Every member of the normalized class is below its Perron envelope, including at closure
points (the library's interior lemma is strengthened here using the definition of `sSup`). -/
theorem le_zeroBoundarySolution {s b : Set X} {g : X → ℝ}
    (hg : g ∈ zeroBoundaryFamily s b) {x : X} (hx : x ∈ closure s) :
    g x ≤ zeroBoundarySolution s b x := by
  change g x ≤ sSup ((fun h ↦ h x) '' zeroBoundaryFamily s b)
  exact le_csSup
    ⟨1, by
      intro y hy
      obtain ⟨h, hh, hhy⟩ := hy
      rw [← hhy]
      exact (hh.2.1 x hx).2⟩
    ⟨g, hg, rfl⟩

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- A barrier at a `1`-boundary point yields an explicit member of the normalized Perron class. -/
theorem barrierLower_mem_zeroBoundaryFamily {s b : Set X} {q : X}
    (B : SurfaceBarrier s q) {ε A : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hdom : ∀ x ∈ b, 1 ≤ A * B.value x) :
    barrierLower B ε A ∈ zeroBoundaryFamily s b := by
  have hscaled : Rado.SurfaceSubharmonicOn (fun x ↦ A * (-B.value x)) s :=
    SurfaceSubharmonicOn.nonneg_smul B.neg_subharmonic hA
  have hraw₀ : Rado.SurfaceSubharmonicOn
      (fun x ↦ (1 - ε) + A * (-B.value x)) s :=
    SurfaceSubharmonicOn.add (SurfaceSubharmonicOn.const (1 - ε) s) hscaled
  have hraw : Rado.SurfaceSubharmonicOn (fun x ↦ 1 - ε - A * B.value x) s :=
    Rado.surfaceSubharmonicOn_congr hraw₀ fun x _ ↦ by ring
  have hsub₀ := Rado.SurfaceSubharmonicOn.max
    (SurfaceSubharmonicOn.const 0 s) hraw
  have hsub : Rado.SurfaceSubharmonicOn (barrierLower B ε A) s :=
    Rado.surfaceSubharmonicOn_congr hsub₀ fun x _ ↦ rfl
  have hcontRaw : ContinuousOn (fun x ↦ 1 - ε - A * B.value x) (closure s) :=
    (continuousOn_const.sub continuousOn_const).sub
      (continuousOn_const.mul B.continuousOn)
  refine ⟨hsub, ?_, ContinuousOn.sup continuousOn_const hcontRaw, ?_⟩
  · intro x hx
    have hBnonneg := B.nonnegative x hx
    constructor
    · exact le_max_left _ _
    · apply max_le zero_le_one
      nlinarith [mul_nonneg hA hBnonneg]
  · intro x hxb
    change max 0 (1 - ε - A * B.value x) ≤ 0
    exact max_le le_rfl (by nlinarith [hdom x hxb])

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- At its pole the lower barrier member has the prescribed near-one value. -/
theorem barrierLower_apply_pole {s : Set X} {q : X} (B : SurfaceBarrier s q)
    {ε A : ℝ} (hε : ε ≤ 1) : barrierLower B ε A q = 1 - ε := by
  rw [barrierLower, B.zero, mul_zero, sub_zero, max_eq_right]
  linarith

/-- A barrier at a point of the zero-boundary component gives a uniform upper estimate for the
Perron envelope.  The open set `N` separates the point from the other boundary components. -/
theorem zeroBoundarySolution_le_barrier {s b : Set X} {q : X}
    (hs : IsOpen s) (hsc : IsPreconnected s) (hsne : s.Nonempty)
    (hcompact : IsCompact (closure s)) (hfrontier : (frontier s).Nonempty)
    (hbs : Disjoint b s) (B : SurfaceBarrier s q)
    {N : Set X} (hN : IsOpen N) (hqN : q ∈ N)
    (hNb : frontier s ∩ N ⊆ b) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ closure s,
      zeroBoundarySolution s b x ≤ ε + A * B.value x := by
  have hfrontierCompact : IsCompact (frontier s) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfarCompact : IsCompact (frontier s \ N) := by
    rw [Set.sdiff_eq]
    exact hfrontierCompact.inter_right hN.isClosed_compl
  have hqfar : q ∉ frontier s \ N := fun h ↦ h.2 hqN
  obtain ⟨A, hA, hAdom⟩ :=
    B.exists_multiplier hfarCompact hqfar
      (fun _ hx ↦ frontier_subset_closure hx.1)
  refine ⟨A, hA, ?_⟩
  intro x hx
  have hperron := isPerronFamily_zeroBoundaryFamily hs hbs
  apply hperron.perronSup_le
  intro g hg
  let d : X → ℝ := fun y ↦ g y + A * (-B.value y) + (-ε)
  have hscaled : Rado.SurfaceSubharmonicOn (fun y ↦ A * (-B.value y)) s :=
    SurfaceSubharmonicOn.nonneg_smul B.neg_subharmonic hA
  have hd₀ : Rado.SurfaceSubharmonicOn (fun y ↦ g y + A * (-B.value y)) s :=
    SurfaceSubharmonicOn.add hg.1 hscaled
  have hd₁ : Rado.SurfaceSubharmonicOn
      (fun y ↦ (g y + A * (-B.value y)) + (-ε)) s :=
    SurfaceSubharmonicOn.add hd₀ (SurfaceSubharmonicOn.const (-ε) s)
  have hdsub : Rado.SurfaceSubharmonicOn d s := hd₁
  have hdcont : ContinuousOn d (closure s) :=
    (hg.2.2.1.add (continuousOn_const.mul B.continuousOn.neg)).add continuousOn_const
  have hdbd : ∀ y ∈ frontier s, d y ≤ 0 := by
    intro y hy
    have hycl : y ∈ closure s := frontier_subset_closure hy
    have hgupper := (hg.2.1 y hycl).2
    have hBnonneg := B.nonnegative y hycl
    by_cases hyN : y ∈ N
    · have hgzero := hg.2.2.2 y (hNb ⟨hy, hyN⟩)
      dsimp [d]
      nlinarith [mul_nonneg hA hBnonneg]
    · have hmul := hAdom y ⟨hy, hyN⟩
      dsimp [d]
      nlinarith
  have hdx : d x ≤ 0 :=
    SurfaceSubharmonicOn.le_of_frontier_le hdsub hs hsc hsne hcompact hdcont
      hfrontier hdbd x hx
  dsimp [d] at hdx
  nlinarith

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- The explicit lower barrier is bounded above by the Perron envelope at every closure point. -/
theorem barrierLower_le_zeroBoundarySolution {s b : Set X} {q : X}
    (B : SurfaceBarrier s q) {ε A : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hdom : ∀ x ∈ b, 1 ≤ A * B.value x) {x : X} (hx : x ∈ closure s) :
    barrierLower B ε A x ≤ zeroBoundarySolution s b x :=
  le_zeroBoundarySolution
    (barrierLower_mem_zeroBoundaryFamily B hε hA hdom) hx

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- At a boundary point away from the distinguished compact component, the Perron envelope has
the exact value one. -/
theorem zeroBoundarySolution_eq_one {s b : Set X} {q : X}
    (B : SurfaceBarrier s q) (hqcl : q ∈ closure s)
    (hbcompact : IsCompact b) (hbq : q ∉ b) (hbsub : b ⊆ closure s) :
    zeroBoundarySolution s b q = 1 := by
  obtain ⟨A, hA, hAdom⟩ := B.exists_multiplier hbcompact hbq hbsub
  apply le_antisymm (zeroBoundarySolution_mem_Icc hqcl).2
  have hle := barrierLower_le_zeroBoundarySolution B (ε := 0) (A := A)
    (by norm_num) hA hAdom hqcl
  rw [barrierLower_apply_pole B (by norm_num)] at hle
  norm_num at hle ⊢
  exact hle

/-- Boundary continuity at a point of the distinguished zero-boundary component. -/
theorem continuousWithinAt_zeroBoundarySolution_of_mem_zero {s b : Set X} {q : X}
    (hs : IsOpen s) (hsc : IsPreconnected s) (hsne : s.Nonempty)
    (hcompact : IsCompact (closure s)) (hfrontier : (frontier s).Nonempty)
    (hbs : Disjoint b s) (hqfrontier : q ∈ frontier s) (hqb : q ∈ b)
    (B : SurfaceBarrier s q) {N : Set X} (hN : IsOpen N) (hqN : q ∈ N)
    (hNb : frontier s ∩ N ⊆ b) :
    ContinuousWithinAt (zeroBoundarySolution s b) (closure s) q := by
  have hqcl : q ∈ closure s := frontier_subset_closure hqfrontier
  have hpq : zeroBoundarySolution s b q = 0 :=
    zeroBoundarySolution_eq_zero hqcl hqb
  rw [ContinuousWithinAt, hpq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA, hupper⟩ := zeroBoundarySolution_le_barrier hs hsc hsne hcompact
    hfrontier hbs B hN hqN hNb (ε := ε / 2) (by linarith)
  have hBtend : Tendsto B.value (𝓝[closure s] q) (𝓝 0) := by
    have h := B.continuousOn q hqcl
    change Tendsto B.value (𝓝[closure s] q) (𝓝 (B.value q)) at h
    simpa only [B.zero] using h
  have hABtend : Tendsto (fun x ↦ A * B.value x) (𝓝[closure s] q) (𝓝 0) := by
    simpa only [mul_zero] using hBtend.const_mul A
  have hABsmall := (Metric.tendsto_nhds.mp hABtend) (ε / 2) (by linarith)
  filter_upwards [self_mem_nhdsWithin, hABsmall] with x hx hdist
  have hmul_nonneg : 0 ≤ A * B.value x := mul_nonneg hA (B.nonnegative x hx)
  have hmul_lt : A * B.value x < ε / 2 := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hmul_nonneg] at hdist
  have hpnonneg := (zeroBoundarySolution_mem_Icc (b := b) hx).1
  have hpupper := hupper x hx
  calc
    dist (zeroBoundarySolution s b x) 0 = |zeroBoundarySolution s b x| := by
      rw [Real.dist_eq, sub_zero]
    _ = zeroBoundarySolution s b x := abs_of_nonneg hpnonneg
    _ ≤ ε / 2 + A * B.value x := hpupper
    _ < ε := by linarith

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- Boundary continuity at a point of the complementary one-boundary component. -/
theorem continuousWithinAt_zeroBoundarySolution_of_not_mem_zero {s b : Set X} {q : X}
    (hqcl : q ∈ closure s) (hbcompact : IsCompact b) (hbq : q ∉ b)
    (hbsub : b ⊆ closure s) (B : SurfaceBarrier s q) :
    ContinuousWithinAt (zeroBoundarySolution s b) (closure s) q := by
  obtain ⟨A, hA, hAdom⟩ := B.exists_multiplier hbcompact hbq hbsub
  have hpq : zeroBoundarySolution s b q = 1 :=
    zeroBoundarySolution_eq_one B hqcl hbcompact hbq hbsub
  rw [ContinuousWithinAt, hpq, Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min (ε / 2) (1 / 2)
  have hηpos : 0 < η := lt_min (by linarith) (by norm_num)
  have hηle : η ≤ ε / 2 := min_le_left _ _
  have hBtend : Tendsto B.value (𝓝[closure s] q) (𝓝 0) := by
    have h := B.continuousOn q hqcl
    change Tendsto B.value (𝓝[closure s] q) (𝓝 (B.value q)) at h
    simpa only [B.zero] using h
  have hABtend : Tendsto (fun x ↦ A * B.value x) (𝓝[closure s] q) (𝓝 0) := by
    simpa only [mul_zero] using hBtend.const_mul A
  have hABsmall := (Metric.tendsto_nhds.mp hABtend) (ε / 2) (by linarith)
  filter_upwards [self_mem_nhdsWithin, hABsmall] with x hx hdist
  have hmul_nonneg : 0 ≤ A * B.value x := mul_nonneg hA (B.nonnegative x hx)
  have hmul_lt : A * B.value x < ε / 2 := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hmul_nonneg] at hdist
  have hlower := barrierLower_le_zeroBoundarySolution B (ε := η) (A := A)
    hηpos.le hA hAdom hx
  have hpLower : 1 - η - A * B.value x ≤ zeroBoundarySolution s b x :=
    (le_max_right 0 (1 - η - A * B.value x)).trans hlower
  have hpupper := (zeroBoundarySolution_mem_Icc (b := b) hx).2
  calc
    dist (zeroBoundarySolution s b x) 1 =
        |zeroBoundarySolution s b x - 1| := by rw [Real.dist_eq]
    _ = -(zeroBoundarySolution s b x - 1) :=
      abs_of_nonpos (sub_nonpos.mpr hpupper)
    _ < ε := by linarith

/-! ## Regular two-boundary domains -/

/-- The exact regularity package needed for the normalized two-boundary Dirichlet problem. -/
structure RegularTwoBoundaryDomain (s b : Set X) where
  isOpen : IsOpen s
  isPreconnected : IsPreconnected s
  nonempty : s.Nonempty
  compact_closure : IsCompact (closure s)
  frontier_nonempty : (frontier s).Nonempty
  zero_subset_frontier : b ⊆ frontier s
  zero_compact : IsCompact b
  barrier : ∀ q ∈ frontier s, SurfaceBarrier s q
  zero_relative_open : ∀ q ∈ b, ∃ N : Set X,
    IsOpen N ∧ q ∈ N ∧ frontier s ∩ N ⊆ b

namespace RegularTwoBoundaryDomain

variable {s b : Set X} (hD : RegularTwoBoundaryDomain s b)

include hD

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem disjoint_zero_domain : Disjoint b s := by
  rw [Set.disjoint_left]
  intro q hqb hqs
  apply (hD.zero_subset_frontier hqb).2
  simpa only [hD.isOpen.interior_eq] using hqs

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem zero_subset_closure : b ⊆ closure s :=
  hD.zero_subset_frontier.trans frontier_subset_closure

/-- The normalized solution is continuous on the entire closure. -/
theorem continuousOn_zeroBoundarySolution :
    ContinuousOn (zeroBoundarySolution s b) (closure s) := by
  intro q hqcl
  by_cases hqs : q ∈ s
  · have hharm := zeroBoundarySolution_surfaceHarmonicOn hD.isOpen hD.disjoint_zero_domain
    exact (hharm.continuousOn q hqs).continuousAt
      (hD.isOpen.mem_nhds hqs) |>.continuousWithinAt
  · have hqfrontier : q ∈ frontier s := by
      rw [hD.isOpen.frontier_eq]
      exact ⟨hqcl, hqs⟩
    by_cases hqb : q ∈ b
    · obtain ⟨N, hN, hqN, hNb⟩ := hD.zero_relative_open q hqb
      exact continuousWithinAt_zeroBoundarySolution_of_mem_zero hD.isOpen hD.isPreconnected
        hD.nonempty hD.compact_closure hD.frontier_nonempty hD.disjoint_zero_domain
        hqfrontier hqb (hD.barrier q hqfrontier) hN hqN hNb
    · exact continuousWithinAt_zeroBoundarySolution_of_not_mem_zero hqcl hD.zero_compact
        hqb hD.zero_subset_closure (hD.barrier q hqfrontier)

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- The solution takes the exact `0/1` data on the frontier. -/
theorem zeroBoundarySolution_frontier_values {q : X} (hq : q ∈ frontier s) :
    zeroBoundarySolution s b q = if q ∈ b then 0 else 1 := by
  classical
  split_ifs with hqb
  · exact zeroBoundarySolution_eq_zero (frontier_subset_closure hq) hqb
  · exact zeroBoundarySolution_eq_one (hD.barrier q hq) (frontier_subset_closure hq)
      hD.zero_compact hqb hD.zero_subset_closure

/-- Existence-and-regularity form of the normalized two-boundary Dirichlet solution. -/
theorem normalized_dirichlet_solution :
    Rado.SurfaceHarmonicOn (zeroBoundarySolution s b) s ∧
      ContinuousOn (zeroBoundarySolution s b) (closure s) ∧
      (∀ x ∈ closure s, zeroBoundarySolution s b x ∈ Icc (0 : ℝ) 1) ∧
      ∀ q ∈ frontier s, zeroBoundarySolution s b q = if q ∈ b then 0 else 1 := by
  classical
  exact ⟨zeroBoundarySolution_surfaceHarmonicOn hD.isOpen hD.disjoint_zero_domain,
    hD.continuousOn_zeroBoundarySolution,
    fun _ hx ↦ zeroBoundarySolution_mem_Icc (b := b) hx,
    fun _ hq ↦ hD.zeroBoundarySolution_frontier_values hq⟩

/-- If both boundary values occur, the normalized solution is strictly positive in the
interior. -/
theorem zeroBoundarySolution_pos
    (hone : (frontier s \ b).Nonempty) {x : X} (hx : x ∈ s) :
    0 < zeroBoundarySolution s b x := by
  let v := zeroBoundarySolution s b
  have hvharm : Rado.SurfaceHarmonicOn v s :=
    zeroBoundarySolution_surfaceHarmonicOn hD.isOpen hD.disjoint_zero_domain
  have hvcont : ContinuousOn v (closure s) := hD.continuousOn_zeroBoundarySolution
  have hvnonneg : 0 ≤ v x := (zeroBoundarySolution_mem_Icc (subset_closure hx)).1
  by_contra hnot
  have hvx : v x = 0 := le_antisymm (le_of_not_gt hnot) hvnonneg
  have hmax : IsMaxOn (-v) s x := by
    intro y hy
    have hy0 : 0 ≤ v y := (zeroBoundarySolution_mem_Icc (subset_closure hy)).1
    change -v y ≤ -v x
    rw [hvx, neg_zero]
    exact neg_nonpos.mpr hy0
  have hnegEq : EqOn (-v) (fun _ ↦ (-v) x) s :=
    Submission.BorderedDiskUniformization.SurfaceSubharmonicOn.eqOn_const_of_isMaxOn
      hvharm.neg.surfaceSubharmonicOn hD.isOpen hD.isPreconnected hx hmax
  have hvEq : EqOn v (fun _ ↦ v x) s := by
    intro y hy
    have heq := hnegEq hy
    simpa only [Pi.neg_apply, neg_inj] using heq
  obtain ⟨q, hqfront, hqnotb⟩ := hone
  have hqcl : q ∈ closure s := frontier_subset_closure hqfront
  have hvqconst : v q = v x :=
    ((hvcont q hqcl).mono subset_closure).eq_const_of_mem_closure hqcl hvEq
  have hvq : v q = 1 := by
    have := hD.zeroBoundarySolution_frontier_values hqfront
    simpa [v, hqnotb] using this
  rw [hvq, hvx] at hvqconst
  norm_num at hvqconst

/-- If the zero boundary component is nonempty, the normalized solution is strictly below one
in the interior. -/
theorem zeroBoundarySolution_lt_one
    (hzero : b.Nonempty) {x : X} (hx : x ∈ s) :
    zeroBoundarySolution s b x < 1 := by
  let v := zeroBoundarySolution s b
  have hvharm : Rado.SurfaceHarmonicOn v s :=
    zeroBoundarySolution_surfaceHarmonicOn hD.isOpen hD.disjoint_zero_domain
  have hvcont : ContinuousOn v (closure s) := hD.continuousOn_zeroBoundarySolution
  have hvupper : v x ≤ 1 := (zeroBoundarySolution_mem_Icc (subset_closure hx)).2
  by_contra hnot
  have hvx : v x = 1 := le_antisymm hvupper (le_of_not_gt hnot)
  have hmax : IsMaxOn v s x := by
    intro y hy
    have hy1 : v y ≤ 1 := (zeroBoundarySolution_mem_Icc (subset_closure hy)).2
    rwa [hvx]
  have hvEq : EqOn v (fun _ ↦ v x) s :=
    Submission.BorderedDiskUniformization.SurfaceSubharmonicOn.eqOn_const_of_isMaxOn
      hvharm.surfaceSubharmonicOn hD.isOpen hD.isPreconnected hx hmax
  obtain ⟨q, hqb⟩ := hzero
  have hqfront : q ∈ frontier s := hD.zero_subset_frontier hqb
  have hqcl : q ∈ closure s := frontier_subset_closure hqfront
  have hvqconst : v q = v x :=
    ((hvcont q hqcl).mono subset_closure).eq_const_of_mem_closure hqcl hvEq
  have hvq : v q = 0 := zeroBoundarySolution_eq_zero hqcl hqb
  rw [hvq, hvx] at hvqconst
  norm_num at hvqconst

end RegularTwoBoundaryDomain

end

end Submission.BorderedDiskUniformization
