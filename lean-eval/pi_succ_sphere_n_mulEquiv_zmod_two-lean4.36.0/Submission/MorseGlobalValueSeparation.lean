import Submission.MorseGlobalCutoffAtlas
import Submission.FiniteDisjointSmoothCutoff
import Submission.FiniteGlobalVerticalAmplitude

/-!
# Finite global centers for critical-value separation

The shared-cutoff construction owns the full compact critical locus through a
finite set of chart parameters.  For value separation, however, the relevant
indexing set must consist of the *ambient critical points themselves*: a point
may have several chart owners, while it must receive only one local vertical
shift.  This file first removes those duplicates canonically and then installs
pairwise disjoint middle-slab cutoffs around the resulting finite event set.
-/

noncomputable section

open Set Function Metric Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Submission

variable {n : ℕ}

namespace SmallVerticalAmplitude

/-- A strengthened scaling constructor exposing the quantitative margin needed
to invert the resulting amplitude once more. -/
theorem exists_scaled_twice_K_lt_one
    (raw : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (hraw : ContDiff ℝ ∞ raw)
    (hsupp : HasCompactSupport raw)
    (hcollar : ∀ v, tcoord v ≤ 1 / 4 ∨ 3 / 4 ≤ tcoord v → raw v = 0) :
    ∃ ε > 0, ∃ a : SmallVerticalAmplitude (n := n),
      2 * a.K < 1 ∧ a.toFun = fun v => ε * raw v := by
  obtain ⟨K, hK⟩ := hraw.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  let ε : ℝ := 1 / (4 * ((K : ℝ) + 1))
  have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hden : 0 < 4 * ((K : ℝ) + 1) := by positivity
  have hε : 0 < ε := one_div_pos.mpr hden
  have htwiceReal : 2 * (ε * (K : ℝ)) < 1 := by
    have hnum : 2 * (K : ℝ) < 4 * ((K : ℝ) + 1) := by linarith
    calc
      2 * (ε * (K : ℝ)) =
          (2 * (K : ℝ)) / (4 * ((K : ℝ) + 1)) := by
            dsimp [ε]
            field_simp
      _ < 1 := (div_lt_one hden).2 hnum
  let κ : NNReal := ⟨ε * (K : ℝ), mul_nonneg hε.le hK0⟩
  have htwiceκ : 2 * κ < 1 := by
    exact_mod_cast htwiceReal
  have hκ : κ < 1 := by
    have hκ0 : 0 ≤ κ := bot_le
    nlinarith
  let scaled : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun v => ε * raw v
  have hscaled : ContDiff ℝ ∞ scaled := contDiff_const.mul hraw
  have hscaledLip : LipschitzWith κ scaled := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x z
    have h := hK.dist_le_mul x z
    have h' := mul_le_mul_of_nonneg_left h hε.le
    dsimp [scaled, κ]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε]
    change ε * |raw x - raw z| ≤ (ε * (K : ℝ)) * dist x z
    exact h'.trans_eq (by ring)
  have hfd (v : EuclideanSpace ℝ (Fin (n + 2))) :
      fderiv ℝ scaled v = ε • fderiv ℝ raw v := by
    exact ((hraw.differentiable (by simp) v).hasFDerivAt.const_mul ε).fderiv
  have hsmall (v : EuclideanSpace ℝ (Fin (n + 2))) :
      ‖fderiv ℝ scaled v‖ < 1 := by
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hderiv : ‖fderiv ℝ raw v‖ ≤ (K : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ hK
    have hhalf : ε * (K : ℝ) < 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hderiv hε.le).trans_lt hhalf
  let base := VerticalAmplitude.ofNormFDerivLtOne scaled hscaled
    (fun v hv => by simp [scaled, hcollar v hv]) hsmall
  refine ⟨ε, hε, {
    toVerticalAmplitude := base
    K := κ
    K_lt_one := hκ
    lipschitz := hscaledLip }, htwiceκ, rfl⟩

/-- The strengthened scaling can additionally be chosen below any prescribed
positive bound.  This is the form needed to combine global invertibility with
an independently obtained compact `C¹`-stability radius. -/
theorem exists_scaled_twice_K_lt_one_below
    (raw : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (hraw : ContDiff ℝ ∞ raw)
    (hsupp : HasCompactSupport raw)
    (hcollar : ∀ v, tcoord v ≤ 1 / 4 ∨ 3 / 4 ≤ tcoord v → raw v = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε < δ ∧ ∃ a : SmallVerticalAmplitude (n := n),
      2 * a.K < 1 ∧ a.toFun = fun v => ε * raw v := by
  obtain ⟨K, hK⟩ := hraw.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  let baseScale : ℝ := 1 / (4 * ((K : ℝ) + 1))
  let ε : ℝ := min (δ / 2) baseScale
  have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hden : 0 < 4 * ((K : ℝ) + 1) := by positivity
  have hbase : 0 < baseScale := one_div_pos.mpr hden
  have hε : 0 < ε := by
    exact lt_min (half_pos hδ) hbase
  have hεδ : ε < δ := by
    have hle : ε ≤ δ / 2 := min_le_left _ _
    linarith
  have htwiceBase : 2 * (baseScale * (K : ℝ)) < 1 := by
    have hnum : 2 * (K : ℝ) < 4 * ((K : ℝ) + 1) := by linarith
    calc
      2 * (baseScale * (K : ℝ)) =
          (2 * (K : ℝ)) / (4 * ((K : ℝ) + 1)) := by
            dsimp [baseScale]
            field_simp
      _ < 1 := (div_lt_one hden).2 hnum
  have htwiceReal : 2 * (ε * (K : ℝ)) < 1 := by
    have hle : ε * (K : ℝ) ≤ baseScale * (K : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hK0
    linarith
  let κ : NNReal := ⟨ε * (K : ℝ), mul_nonneg hε.le hK0⟩
  have htwiceκ : 2 * κ < 1 := by
    exact_mod_cast htwiceReal
  have hκ : κ < 1 := by
    have hκ0 : 0 ≤ κ := bot_le
    nlinarith
  let scaled : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun v => ε * raw v
  have hscaled : ContDiff ℝ ∞ scaled := contDiff_const.mul hraw
  have hscaledLip : LipschitzWith κ scaled := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x z
    have h := hK.dist_le_mul x z
    have h' := mul_le_mul_of_nonneg_left h hε.le
    dsimp [scaled, κ]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε]
    change ε * |raw x - raw z| ≤ (ε * (K : ℝ)) * dist x z
    exact h'.trans_eq (by ring)
  have hfd (v : EuclideanSpace ℝ (Fin (n + 2))) :
      fderiv ℝ scaled v = ε • fderiv ℝ raw v := by
    exact ((hraw.differentiable (by simp) v).hasFDerivAt.const_mul ε).fderiv
  have hsmall (v : EuclideanSpace ℝ (Fin (n + 2))) :
      ‖fderiv ℝ scaled v‖ < 1 := by
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hderiv : ‖fderiv ℝ raw v‖ ≤ (K : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ hK
    have hhalf : ε * (K : ℝ) < 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hderiv hε.le).trans_lt hhalf
  let base := VerticalAmplitude.ofNormFDerivLtOne scaled hscaled
    (fun v hv => by simp [scaled, hcollar v hv]) hsmall
  refine ⟨ε, hε, hεδ, {
    toVerticalAmplitude := base
    K := κ
    K_lt_one := hκ
    lipschitz := hscaledLip }, htwiceκ, rfl⟩

/-- If the forward amplitude is locally the constant `c` at `x`, its inverse
diffeomorphism is locally translation by `-c` at the forward image of `x`. -/
theorem eventuallyEq_diffeomorph_symm_translation
    (a : SmallVerticalAmplitude (n := n))
    {x : EuclideanSpace ℝ (Fin (n + 2))} {c : ℝ}
    (ha : a.toFun =ᶠ[nhds x] (fun _ => c)) :
    (fun w => a.diffeomorph.symm w) =ᶠ[nhds (a.diffeomorph x)]
      (fun w => w - c • timeVec) := by
  have htend : Tendsto (fun w => a.diffeomorph.symm w)
      (nhds (a.diffeomorph x)) (nhds x) := by
    have hc := (a.diffeomorph.symm.continuous.continuousAt :
      ContinuousAt (fun w => a.diffeomorph.symm w) (a.diffeomorph x))
    change Tendsto (fun w => a.diffeomorph.symm w)
      (nhds (a.diffeomorph x))
      (nhds (a.diffeomorph.symm (a.diffeomorph x))) at hc
    rw [a.diffeomorph.symm_apply_apply] at hc
    exact hc
  have hacomp : ∀ᶠ w in nhds (a.diffeomorph x),
      a (a.diffeomorph.symm w) = c := htend.eventually ha
  filter_upwards [hacomp] with w hw
  have hinv : a.diffeomorph (a.diffeomorph.symm w) = w :=
    a.diffeomorph.apply_symm_apply w
  rw [SmallVerticalAmplitude.diffeomorph_apply] at hinv
  change a.diffeomorph.symm w = w - c • timeVec
  change a.diffeomorph.symm w + a (a.diffeomorph.symm w) • timeVec = w at hinv
  rw [hw] at hinv
  calc
    a.diffeomorph.symm w =
        (a.diffeomorph.symm w + c • timeVec) - c • timeVec := by abel
    _ = w - c • timeVec := by rw [hinv]

/-- Local constancy is exactly the hypothesis under which a second inverse
pullback transports time-criticality without changing it. -/
theorem forward_mem_inversePullback_timeCritical_iff_of_eventuallyEq
    (a : SmallVerticalAmplitude (n := n))
    (hsmall : 2 * a.K < 1) (D : FramedLevelCobordism n)
    {x : EuclideanSpace ℝ (Fin (n + 2))} {c : ℝ}
    (ha : a.toFun =ᶠ[nhds x] (fun _ => c)) :
    a.diffeomorph x ∈
        timeCritical ((a.inverse hsmall).toVerticalAmplitude.pullback D).G ↔
      x ∈ timeCritical D.G := by
  let y : EuclideanSpace ℝ (Fin (n + 2)) := a.diffeomorph x
  let translate : EuclideanSpace ℝ (Fin (n + 2)) →
      EuclideanSpace ℝ (Fin (n + 2)) := fun w => w - c • timeVec
  have hsymm : (fun w => a.diffeomorph.symm w) =ᶠ[nhds y] translate := by
    simpa [y, translate] using a.eventuallyEq_diffeomorph_symm_translation ha
  have hshift : (fun w => verticalShift (a.inverse hsmall) w) =ᶠ[nhds y]
      translate := by
    filter_upwards [hsymm] with w hw
    rw [← SmallVerticalAmplitude.diffeomorph_apply,
      a.inverse_diffeomorph hsmall]
    exact hw
  have hlocal :
      (fun w => ((a.inverse hsmall).toVerticalAmplitude.pullback D).G w)
          =ᶠ[nhds y] (fun w => D.G (translate w)) := by
    filter_upwards [hshift] with w hw
    rw [VerticalAmplitude.pullback_G, hw]
  have hax : a x = c := ha.self_of_nhds
  have hy : y = x + c • timeVec := by
    dsimp [y]
    rw [verticalShift, hax]
  have htranslate : translate y = x := by
    dsimp [translate]
    rw [hy]
    abel
  have hvalue :
      ((a.inverse hsmall).toVerticalAmplitude.pullback D).G y = D.G x := by
    have h := hlocal.self_of_nhds
    change ((a.inverse hsmall).toVerticalAmplitude.pullback D).G y =
      D.G (translate y) at h
    rw [h, htranslate]
  have htranslateDeriv :
      HasFDerivAt translate (ContinuousLinearMap.id ℝ _) y := by
    exact (hasFDerivAt_id y).sub_const (c • timeVec)
  have hcomposedDeriv :
      fderiv ℝ (fun w => D.G (translate w)) y = fderiv ℝ D.G x := by
    have hD := (D.smooth.differentiable (by simp) (translate y)).hasFDerivAt
    have hcomp := hD.comp y htranslateDeriv
    calc
      fderiv ℝ (fun w => D.G (translate w)) y =
          fderiv ℝ D.G (translate y) := by
            simpa [Function.comp_def] using hcomp.fderiv
      _ = fderiv ℝ D.G x := by rw [htranslate]
  have hderiv :
      fderiv ℝ ((a.inverse hsmall).toVerticalAmplitude.pullback D).G y =
        fderiv ℝ D.G x := by
    rw [hlocal.fderiv_eq, hcomposedDeriv]
  change
    (((a.inverse hsmall).toVerticalAmplitude.pullback D).G y = 0 ∧
        ¬Surjective
          (spatialDeriv
            ((a.inverse hsmall).toVerticalAmplitude.pullback D).G y)) ↔
      D.G x = 0 ∧ ¬Surjective (spatialDeriv D.G x)
  have hspatial :
      spatialDeriv ((a.inverse hsmall).toVerticalAmplitude.pullback D).G y =
        spatialDeriv D.G x := by
    unfold spatialDeriv
    rw [hderiv]
  rw [hvalue, hspatial]

end SmallVerticalAmplitude

namespace FiniteGlobalVerticalAmplitude

variable {Ι : Type*} [Fintype Ι]

/-- A finite compatible family of local raw amplitudes admits one common
positive scale and a global amplitude with enough margin for inversion. -/
theorem exists_twiceSmall_of_finite
    (raw : Ι → EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (core : Ι → Set (EuclideanSpace ℝ (Fin (n + 2))))
    (hsmooth : ∀ i, ContDiff ℝ ∞ (raw i))
    (hsupp : ∀ i, HasCompactSupport (raw i))
    (hcollar : ∀ i v,
      tcoord v ≤ 1 / 4 ∨ 3 / 4 ≤ tcoord v → raw i v = 0)
    (noninterference : ∀ i v, v ∈ core i →
      ∀ j, j ≠ i → raw j v = 0) :
    ∃ ε > 0, ∃ a : SmallVerticalAmplitude (n := n),
      2 * a.K < 1 ∧
      a.toFun = (fun v => ε * totalRaw raw v) ∧
      ∀ i v, v ∈ core i → a v = ε * raw i v := by
  obtain ⟨ε, hε, a, htwice, ha⟩ :=
    SmallVerticalAmplitude.exists_scaled_twice_K_lt_one
      (totalRaw raw) (contDiff_totalRaw raw hsmooth)
      (hasCompactSupport_totalRaw raw hsupp)
      (totalRaw_collar_zero raw hcollar)
  refine ⟨ε, hε, a, htwice, ha, ?_⟩
  intro i v hv
  rw [show a.toFun v = ε * totalRaw raw v by rw [ha]]
  rw [totalRaw_eq_on_core raw core noninterference i hv]

end FiniteGlobalVerticalAmplitude

namespace FiniteIFTSurfaceCover.SharedCutoffMorseData

variable {C : FramedLevelCobordism n} {I : Type*} [Fintype I]
variable {B : FiniteIFTSurfaceCover C I}
variable {K U : Set (EuclideanSpace ℝ (Fin (n + 2)))}
  {χ : SmoothCutoff K U}

/-- The ambient critical locus is finite, even though its chart-indexed owner
set can contain several representatives of the same point. -/
theorem finite_coreCriticalPoints (R : B.SharedCutoffMorseData χ) :
    (coreCriticalPoints (R.output)).Finite := by
  rw [← R.centers_exact]
  exact R.finite_criticalParameters.image R.center

/-- The exact, duplicate-free finite set of ambient global critical centers. -/
def criticalCenters (R : B.SharedCutoffMorseData χ) :
    Finset (EuclideanSpace ℝ (Fin (n + 2))) :=
  R.finite_coreCriticalPoints.toFinset

@[simp] theorem mem_criticalCenters_iff
    (R : B.SharedCutoffMorseData χ)
    {v : EuclideanSpace ℝ (Fin (n + 2))} :
    v ∈ R.criticalCenters ↔ v ∈ coreCriticalPoints R.output := by
  exact Set.Finite.mem_toFinset R.finite_coreCriticalPoints

/-- The finite event type indexes ambient points, not chart owners.  Hence it
is duplicate-free by construction. -/
abbrev GlobalCriticalEvent (R : B.SharedCutoffMorseData χ) :=
  {v : EuclideanSpace ℝ (Fin (n + 2)) // v ∈ R.criticalCenters}

/-- The ambient center of a duplicate-free global event. -/
def criticalEventCenter (R : B.SharedCutoffMorseData χ) :
    GlobalCriticalEvent R → EuclideanSpace ℝ (Fin (n + 2)) :=
  fun e => e.1

theorem criticalEventCenter_injective (R : B.SharedCutoffMorseData χ) :
    Injective R.criticalEventCenter :=
  Subtype.val_injective

/-- Collar regularity makes the endpoints of the compact core strict: every
actual critical point lies in the open middle slab. -/
theorem coreCriticalPoint_mem_openMiddle
    (D : FramedLevelCobordism n)
    {v : EuclideanSpace ℝ (Fin (n + 2))}
    (hv : v ∈ coreCriticalPoints D) :
    1 / 4 < tcoord v ∧ tcoord v < 3 / 4 := by
  have hlower : (1 / 4 : ℝ) < tcoord v := by
    by_contra h
    exact hv.1.2
      ((D.sliceRegular_of_le_quarter (le_of_not_gt h)) v hv.1.1 rfl)
  have hupper : tcoord v < (3 / 4 : ℝ) := by
    by_contra h
    exact hv.1.2
      ((D.sliceRegular_of_three_quarter_le (le_of_not_gt h)) v hv.1.1 rfl)
  exact ⟨hlower, hupper⟩

theorem criticalEventCenter_mem_openMiddle
    (R : B.SharedCutoffMorseData χ) (e : GlobalCriticalEvent R) :
    1 / 4 < tcoord (R.criticalEventCenter e) ∧
      tcoord (R.criticalEventCenter e) < 3 / 4 := by
  apply coreCriticalPoint_mem_openMiddle R.output
  exact R.mem_criticalCenters_iff.mp e.2

/-- Pairwise disjoint local cutoffs exist around all exact ambient critical
centers.  Since the event type has no duplicate centers, each critical point
can subsequently receive one independent constant vertical shift. -/
theorem nonempty_disjointCriticalCutoffs
    (R : B.SharedCutoffMorseData χ) :
    Nonempty (FiniteDisjointMiddleCutoffs R.criticalEventCenter) := by
  apply FiniteDisjointMiddleCutoffs.exists_of_injective_interior
  · exact R.criticalEventCenter_injective
  · exact R.criticalEventCenter_mem_openMiddle

/-! ## A time-compatible family of independent constants -/

/-- A canonical finite index used only to break ties between events that have
the same original critical time. -/
def criticalEventIndex (R : B.SharedCutoffMorseData χ) :
    GlobalCriticalEvent R ≃ Fin (Fintype.card (GlobalCriticalEvent R)) :=
  Fintype.equivFin (GlobalCriticalEvent R)

/-- Lexicographically order events first by their actual time and then by a
finite tie-breaking index. -/
def criticalEventLexKey (R : B.SharedCutoffMorseData χ)
    (e : GlobalCriticalEvent R) :
    ℝ ×ₗ Fin (Fintype.card (GlobalCriticalEvent R)) :=
  toLex (tcoord (R.criticalEventCenter e), R.criticalEventIndex e)

theorem criticalEventLexKey_injective (R : B.SharedCutoffMorseData χ) :
    Injective R.criticalEventLexKey := by
  intro e f hef
  apply R.criticalEventIndex.injective
  exact congrArg (fun z => (ofLex z).2) hef

/-- The event order is the time-first lexicographic order. -/
noncomputable instance criticalEventLinearOrder
    (R : B.SharedCutoffMorseData χ) :
    LinearOrder (GlobalCriticalEvent R) :=
  LinearOrder.lift' R.criticalEventLexKey R.criticalEventLexKey_injective

/-- Prefer the event order over the ambient subtype order. -/
noncomputable instance (priority := high) criticalEventPartialOrder
    (R : B.SharedCutoffMorseData χ) : PartialOrder (GlobalCriticalEvent R) :=
  (criticalEventLinearOrder R).toPartialOrder

/-- Prefer the event order over the ambient subtype order. -/
noncomputable instance (priority := high) criticalEventPreorder
    (R : B.SharedCutoffMorseData χ) : Preorder (GlobalCriticalEvent R) :=
  (criticalEventLinearOrder R).toPreorder

/-- Prefer the event order over the ambient subtype order. -/
noncomputable instance (priority := high) criticalEventLE
    (R : B.SharedCutoffMorseData χ) : LE (GlobalCriticalEvent R) :=
  (criticalEventLinearOrder R).toLE

/-- Prefer the event order over the ambient subtype order. -/
noncomputable instance (priority := high) criticalEventLT
    (R : B.SharedCutoffMorseData χ) : LT (GlobalCriticalEvent R) :=
  (criticalEventLinearOrder R).toLT

theorem criticalEvent_lt_iff (R : B.SharedCutoffMorseData χ)
    {e f : GlobalCriticalEvent R} :
    e < f ↔
      tcoord (R.criticalEventCenter e) < tcoord (R.criticalEventCenter f) ∨
        tcoord (R.criticalEventCenter e) = tcoord (R.criticalEventCenter f) ∧
          R.criticalEventIndex e < R.criticalEventIndex f := by
  exact Prod.Lex.toLex_lt_toLex

/-- Embed the finite time-first event order into the real line.  These values
will be the independent local constants. -/
def criticalEventRankEmbedding (R : B.SharedCutoffMorseData χ) :
    GlobalCriticalEvent R ↪o ℝ :=
  (nonempty_orderEmbedding_of_finite_infinite
    (GlobalCriticalEvent R) ℝ).some

/-- A strictly increasing real rank for the time-first event order. -/
def criticalEventRank (R : B.SharedCutoffMorseData χ)
    (e : GlobalCriticalEvent R) : ℝ :=
  R.criticalEventRankEmbedding e

theorem criticalEventRank_strictMono (R : B.SharedCutoffMorseData χ) :
    StrictMono R.criticalEventRank :=
  R.criticalEventRankEmbedding.strictMono

/-- The proposed new time of an event after applying a common positive scale
to its independent local constant. -/
def shiftedCriticalTime (R : B.SharedCutoffMorseData χ)
    (ε : ℝ) (e : GlobalCriticalEvent R) : ℝ :=
  tcoord (R.criticalEventCenter e) + ε * R.criticalEventRank e

/-- Because the real ranks refine the original time order, *every* positive
common scale separates the shifted event times.  No later upper bound imposed
by smallness can reintroduce a collision. -/
theorem shiftedCriticalTime_strictMono (R : B.SharedCutoffMorseData χ)
    {ε : ℝ} (hε : 0 < ε) :
    StrictMono (R.shiftedCriticalTime ε) := by
  intro e f hef
  have hrank : R.criticalEventRank e < R.criticalEventRank f :=
    R.criticalEventRank_strictMono hef
  have htime : tcoord (R.criticalEventCenter e) ≤
      tcoord (R.criticalEventCenter f) := by
    rcases R.criticalEvent_lt_iff.mp hef with hlt | heq
    · exact hlt.le
    · exact heq.1.le
  exact add_lt_add_of_le_of_lt htime (mul_lt_mul_of_pos_left hrank hε)

theorem shiftedCriticalTime_injective (R : B.SharedCutoffMorseData χ)
    {ε : ℝ} (hε : 0 < ε) :
    Injective (R.shiftedCriticalTime ε) :=
  (R.shiftedCriticalTime_strictMono hε).injective

/-! ## Localizing the constants and assembling one global amplitude -/

/-- The protected core of an event cutoff. -/
def criticalEventCore (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (e : GlobalCriticalEvent R) :
    Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  closedBall (R.criticalEventCenter e) (D.radius e / 2)

/-- The event's real rank, localized by its own smooth cutoff. -/
def criticalValueRaw (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (e : GlobalCriticalEvent R) :
    EuclideanSpace ℝ (Fin (n + 2)) → ℝ :=
  (D.cutoff e).localize (fun _ => R.criticalEventRank e)

theorem criticalValueRaw_smooth (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (e : GlobalCriticalEvent R) :
    ContDiff ℝ ∞ (R.criticalValueRaw D e) :=
  (D.cutoff e).contDiff_localize contDiff_const

theorem criticalValueRaw_compactSupport
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (e : GlobalCriticalEvent R) :
    HasCompactSupport (R.criticalValueRaw D e) :=
  (D.cutoff e).hasCompactSupport_localize _

theorem criticalValueRaw_collar_zero
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (e : GlobalCriticalEvent R)
    (v : EuclideanSpace ℝ (Fin (n + 2)))
    (hv : tcoord v ≤ 1 / 4 ∨ 3 / 4 ≤ tcoord v) :
    R.criticalValueRaw D e v = 0 :=
  (D.cutoff e).localize_collar_zero
    (D.support_subset_middle e) _ v hv

theorem criticalValueRaw_noninterference
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (e : GlobalCriticalEvent R)
    (v : EuclideanSpace ℝ (Fin (n + 2)))
    (hv : v ∈ R.criticalEventCore D e)
    (f : GlobalCriticalEvent R) (hfe : f ≠ e) :
    R.criticalValueRaw D f v = 0 := by
  simpa [criticalValueRaw, criticalEventCore] using
    D.localized_eq_zero_of_mem_core
      (fun g : GlobalCriticalEvent R => fun _ => R.criticalEventRank g)
      e hv f hfe

theorem criticalValueRaw_eq_rank_on_core
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (e : GlobalCriticalEvent R)
    {v : EuclideanSpace ℝ (Fin (n + 2))}
    (hv : v ∈ R.criticalEventCore D e) :
    R.criticalValueRaw D e v = R.criticalEventRank e := by
  exact (D.cutoff e).localize_eq _ hv

theorem criticalEventCenter_mem_core
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (e : GlobalCriticalEvent R) :
    R.criticalEventCenter e ∈ R.criticalEventCore D e := by
  rw [criticalEventCore, mem_closedBall, dist_self]
  linarith [D.radius_pos e]

/-! ## Choosing one chart owner for each duplicate-free ambient event -/

/-- Every ambient event chooses one of its chart-indexed owners.  The choice is
used only to reuse the already constructed local Morse parameter; the event
index itself remains duplicate-free. -/
def criticalEventOwner (R : B.SharedCutoffMorseData χ)
    (e : GlobalCriticalEvent R) :
    {p : Σ _ : I, EuclideanSpace ℝ (Fin 2) //
      p ∈ R.criticalParameters ∧
        R.center p = R.criticalEventCenter e} := by
  have he : R.criticalEventCenter e ∈ coreCriticalPoints R.output :=
    R.mem_criticalCenters_iff.mp e.2
  rw [← R.centers_exact] at he
  exact ⟨Classical.choose he, Classical.choose_spec he⟩

theorem criticalEventOwner_mem (R : B.SharedCutoffMorseData χ)
    (e : GlobalCriticalEvent R) :
    (R.criticalEventOwner e).1 ∈ R.criticalParameters :=
  (R.criticalEventOwner e).2.1

theorem criticalEventOwner_center (R : B.SharedCutoffMorseData χ)
    (e : GlobalCriticalEvent R) :
    R.center (R.criticalEventOwner e).1 = R.criticalEventCenter e :=
  (R.criticalEventOwner e).2.2

/-- The production critical parameter covers the old fiber with arbitrarily
small Morse-coordinate radius.  This strengthens `covers_fiber` precisely in
the form needed to shrink inside a value-shift cutoff core. -/
theorem covers_fiber_within_morseRadius
    (R : B.SharedCutoffMorseData χ)
    (p : Σ _ : I, EuclideanSpace ℝ (Fin 2))
    (hp : p ∈ R.criticalParameters)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v (R.center p) < ε →
      R.output.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < r ∧
        R.criticalAmbientParam p hp u = v := by
  let P := B.chart p.1
  let f := P.cutoffAffineHeight χ R.covector
  let M := R.localMorseNormalForm p hp
  let a := R.amplitude
  let x : EuclideanSpace ℝ (Fin (n + 2)) := P.param p.2
  let c : EuclideanSpace ℝ (Fin (n + 2)) := R.center p
  have hsmooth : ContDiff ℝ ∞ f :=
    P.contDiff_cutoffAffineHeight χ R.covector
  have hf : ContDiffAt ℝ 2 (recenter f p.2) 0 :=
    contDiffAt_infty.mp (contDiff_recenter hsmooth p.2).contDiffAt 2
  have hcrit : fderiv ℝ (recenter f p.2) 0 = 0 :=
    fderiv_eq_zero_of_chartGradient_eq_zero
      (nondegenerateCriticalAt_recenter hsmooth
        (R.critical_nondegenerate p hp)).1
  obtain ⟨δ, hδ, hM⟩ := M.exists_preimage_norm_lt hf hcrit hr
  have hpdom : p.2 ∈ P.domain :=
    B.core_subset_domain p.1 (R.critical_mem_core p hp)
  obtain ⟨ε₀, hε₀, hP⟩ :=
    P.exists_param_of_fiber_near (B.domain_open p.1) hpdom
      (ball_mem_nhds p.2 hδ)
  have hac : a.diffeomorph c = x := by
    have haeq : a.diffeomorph = R.forward.diffeomorph.symm := by
      simpa [a] using R.amplitude_diffeomorph
    rw [haeq]
    dsimp [c, x, center]
    exact R.forward.diffeomorph.symm_apply_apply _
  have htendsto : Tendsto (fun v => a.diffeomorph v)
      (nhds c) (nhds x) := by
    rw [← hac]
    exact a.diffeomorph.continuous.continuousAt
  have hnear : (fun v => a.diffeomorph v) ⁻¹' ball x ε₀ ∈ nhds c :=
    htendsto (ball_mem_nhds x hε₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ε, hε, ?_⟩
  intro v hv hzero
  have hvball : v ∈ ball c ε := by
    simpa [mem_ball, c] using hv
  have haBall : a.diffeomorph v ∈ ball x ε₀ := hball hvball
  have haDist : dist (a.diffeomorph v) (P.param p.2) < ε₀ := by
    simpa [mem_ball, x] using haBall
  have haZero : C.G (a.diffeomorph v) = 0 := by
    simpa [output, VerticalAmplitude.pullback_G,
      SmallVerticalAmplitude.diffeomorph_apply, a] using hzero
  obtain ⟨z, hzball, _hzdom, hzparam⟩ :=
    hP (a.diffeomorph v) haDist haZero
  have hy : ‖z - p.2‖ < δ := by
    simpa [mem_ball, dist_eq_norm] using hzball
  obtain ⟨u, hu, hMu⟩ := hM (z - p.2) hy
  refine ⟨u, hu, ?_⟩
  change R.forward.diffeomorph (P.param (p.2 + M.param u)) = v
  rw [← R.amplitude_diffeomorph_symm]
  calc
    a.diffeomorph.symm (P.param (p.2 + M.param u)) =
        a.diffeomorph.symm (P.param z) := by
          congr 2
          rw [hMu, add_sub_cancel]
    _ = a.diffeomorph.symm (a.diffeomorph v) := by rw [hzparam]
    _ = v := a.diffeomorph.symm_apply_apply v

/-! ## Compact `C¹` stability away from the protected event cores -/

/-- The natural surface parameter of the first shared-cutoff output. -/
def firstOutputParam (R : B.SharedCutoffMorseData χ) (i : I)
    (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  R.forward.diffeomorph ((B.chart i).param z)

/-- The unscaled value-separation amplitude restricted to a first-output
surface chart. -/
def criticalValueRawOnChart (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (i : I) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  FiniteGlobalVerticalAmplitude.totalRaw (R.criticalValueRaw D)
    (R.firstOutputParam i z)

theorem contDiff_criticalValueRawOnChart
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (i : I) : ContDiff ℝ ∞ (R.criticalValueRawOnChart D i) := by
  exact (FiniteGlobalVerticalAmplitude.contDiff_totalRaw
    (R.criticalValueRaw D) (R.criticalValueRaw_smooth D)).comp
      (R.forward.diffeomorph.contDiff.comp (B.chart i).param_smooth)

/-- Joint old height plus a scalar multiple of the unscaled separating
amplitude. -/
def separatedChartTimeUncurried (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (i : I) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (B.chart i).cutoffAffineHeight χ R.covector q.2 +
    q.1 * R.criticalValueRawOnChart D i q.2

theorem contDiff_separatedChartTimeUncurried
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (i : I) : ContDiff ℝ ∞ (R.separatedChartTimeUncurried D i) := by
  exact ((B.chart i).contDiff_cutoffAffineHeight χ R.covector).comp
      contDiff_snd |>.add
    (contDiff_fst.mul ((R.contDiff_criticalValueRawOnChart D i).comp contDiff_snd))

/-- Joint chart gradient of the scaled value-separation family. -/
def separatedChartGradient (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (i : I) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  scalarAdjointCLM
    (rightFDeriv (R.separatedChartTimeUncurried D i) q) 1

theorem contDiff_separatedChartGradient
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (i : I) : ContDiff ℝ ∞ (R.separatedChartGradient D i) := by
  exact (scalarAdjointCLM.contDiff.comp
    (contDiff_rightFDeriv (R.contDiff_separatedChartTimeUncurried D i))).clm_apply
      contDiff_const

theorem separatedChartGradient_eq_chartGradient
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (i : I) (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    R.separatedChartGradient D i (ε, z) =
      chartGradient (fun u => R.separatedChartTimeUncurried D i (ε, u)) z := by
  unfold separatedChartGradient chartGradient
  have h := fderiv_section_eq_rightFDeriv
    (R.contDiff_separatedChartTimeUncurried D i) ε z
  change fderiv ℝ (fun u => R.separatedChartTimeUncurried D i (ε, u)) z =
    rightFDeriv (R.separatedChartTimeUncurried D i) (ε, z) at h
  rw [h]

theorem separatedChartGradient_zero_scale
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (i : I) (z : EuclideanSpace ℝ (Fin 2)) :
    R.separatedChartGradient D i (0, z) =
      (B.chart i).cutoffAffineGradient χ (R.covector, z) := by
  rw [R.separatedChartGradient_eq_chartGradient]
  rw [(B.chart i).cutoffAffineGradient_eq_chartGradient]
  congr 2
  funext u
  simp [separatedChartTimeUncurried]

/-- Parameters protected by at least one event's open constant core. -/
def chartProtectedParameters (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter) (i : I) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ e : GlobalCriticalEvent R,
    R.firstOutputParam i ⁻¹'
      ball (R.criticalEventCenter e) (D.radius e / 2)

theorem isOpen_chartProtectedParameters
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter) (i : I) :
    IsOpen (R.chartProtectedParameters D i) := by
  apply isOpen_iUnion
  intro e
  exact Metric.isOpen_ball.preimage
    (R.forward.diffeomorph.continuous.comp (B.chart i).param_smooth.continuous)

/-- The compact part of a chart core away from all protected event cores. -/
def chartAwayParameters (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter) (i : I) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  B.core i \ R.chartProtectedParameters D i

theorem isCompact_chartAwayParameters
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter) (i : I) :
    IsCompact (R.chartAwayParameters D i) :=
  (B.compact_core i).diff (R.isOpen_chartProtectedParameters D i)

/-- At scale zero, the gradient is nonzero on the compact away set: any zero
would be an old global critical point and hence the center of one of the very
event cores removed from this set. -/
theorem separatedChartGradient_zero_ne_zero_on_away
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter)
    (i : I) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ R.chartAwayParameters D i) :
    R.separatedChartGradient D i (0, z) ≠ 0 := by
  intro hzero
  have hcutoff :
      (B.chart i).cutoffAffineGradient χ (R.covector, z) = 0 := by
    rw [← R.separatedChartGradient_zero_scale D i z]
    exact hzero
  have hdom : (B.chart i).domain ∈ nhds z :=
    (B.domain_open i).mem_nhds (B.core_subset_domain i hz.1)
  have hwcrit : R.firstOutputParam i z ∈ timeCritical R.output.G := by
    exact ((B.chart i).forwardParam_mem_inversePullback_timeCritical_iff_cutoffGradient_eq_zero
      χ R.covector R.forward R.forward_toFun R.twice_K_lt_one hdom).2 hcutoff
  have hlower : (1 / 4 : ℝ) < tcoord (R.firstOutputParam i z) := by
    by_contra h
    exact hwcrit.2
      ((R.output.sliceRegular_of_le_quarter (le_of_not_gt h))
        (R.firstOutputParam i z) hwcrit.1 rfl)
  have hupper : tcoord (R.firstOutputParam i z) < (3 / 4 : ℝ) := by
    by_contra h
    exact hwcrit.2
      ((R.output.sliceRegular_of_three_quarter_le (le_of_not_gt h))
        (R.firstOutputParam i z) hwcrit.1 rfl)
  have hwcore : R.firstOutputParam i z ∈ coreCriticalPoints R.output :=
    ⟨hwcrit, hlower.le, hupper.le⟩
  let e : GlobalCriticalEvent R :=
    ⟨R.firstOutputParam i z, R.mem_criticalCenters_iff.mpr hwcore⟩
  have hprotected : z ∈ R.chartProtectedParameters D i := by
    apply Set.mem_iUnion.mpr
    refine ⟨e, ?_⟩
    change R.firstOutputParam i z ∈
      ball (R.firstOutputParam i z) (D.radius e / 2)
    rw [mem_ball, dist_self]
    linarith [D.radius_pos e]
  exact hz.2 hprotected

/-- Compactness makes nonvanishing uniform for all sufficiently small common
scales on one chart. -/
theorem eventually_separatedChartGradient_ne_zero_on_away
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter) (i : I) :
    ∀ᶠ ε in nhds (0 : ℝ), ∀ z ∈ R.chartAwayParameters D i,
      R.separatedChartGradient D i (ε, z) ≠ 0 := by
  apply (R.isCompact_chartAwayParameters D i).eventually_forall_of_forall_eventually
  intro z hz
  exact (isClosed_singleton.isOpen_compl.preimage
      (R.contDiff_separatedChartGradient D i).continuous).mem_nhds
    (R.separatedChartGradient_zero_ne_zero_on_away D i hz)

/-- One positive scale threshold works on every chart of the finite cover. -/
theorem exists_uniform_valueSeparation_stabilityRadius
    (R : B.SharedCutoffMorseData χ)
    (D : FiniteDisjointMiddleCutoffs R.criticalEventCenter) :
    ∃ δ > 0, ∀ {ε : ℝ}, |ε| < δ → ∀ i z,
      z ∈ R.chartAwayParameters D i →
        R.separatedChartGradient D i (ε, z) ≠ 0 := by
  have hall : ∀ᶠ ε in nhds (0 : ℝ), ∀ i z,
      z ∈ R.chartAwayParameters D i →
        R.separatedChartGradient D i (ε, z) ≠ 0 := by
    exact Filter.eventually_all.mpr fun i =>
      R.eventually_separatedChartGradient_ne_zero_on_away D i
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨δ, hδ, ?_⟩
  intro ε hε i z hz
  have hεball : ε ∈ ball (0 : ℝ) δ := by
    simpa [Real.dist_eq] using hε
  exact hball hεball i z hz

/-- All data for the second, value-separating forward deformation.  The
amplitude is constant on every protected core and already has the `2K < 1`
margin needed for its inverse pullback. -/
structure CriticalValueShiftData (R : B.SharedCutoffMorseData χ) where
  cutoffs : FiniteDisjointMiddleCutoffs R.criticalEventCenter
  scale : ℝ
  scale_pos : 0 < scale
  forward : SmallVerticalAmplitude (n := n)
  twice_K_lt_one : 2 * forward.K < 1
  forward_toFun : forward.toFun = fun v =>
    scale * FiniteGlobalVerticalAmplitude.totalRaw
      (R.criticalValueRaw cutoffs) v
  forward_eq_rank_on_core : ∀ e v,
    v ∈ R.criticalEventCore cutoffs e →
      forward v = scale * R.criticalEventRank e

/-- The exact finite centers, disjoint cutoffs, ordered constants, and one
globally invertible small amplitude can all be chosen automatically. -/
theorem nonempty_criticalValueShiftData
    (R : B.SharedCutoffMorseData χ) :
    Nonempty (CriticalValueShiftData R) := by
  obtain ⟨D⟩ := R.nonempty_disjointCriticalCutoffs
  obtain ⟨ε, hε, a, htwice, ha, hacore⟩ :=
    FiniteGlobalVerticalAmplitude.exists_twiceSmall_of_finite
      (R.criticalValueRaw D) (R.criticalEventCore D)
      (R.criticalValueRaw_smooth D)
      (R.criticalValueRaw_compactSupport D)
      (R.criticalValueRaw_collar_zero D)
      (R.criticalValueRaw_noninterference D)
  refine ⟨{
    cutoffs := D
    scale := ε
    scale_pos := hε
    forward := a
    twice_K_lt_one := htwice
    forward_toFun := ha
    forward_eq_rank_on_core := ?_ }⟩
  intro e v hv
  rw [hacore e v hv, R.criticalValueRaw_eq_rank_on_core D e hv]

/-- Value-separation data whose common scale is additionally chosen inside the
compact stability radius.  Thus no new chart-critical point can occur away
from the protected event cores. -/
structure StableCriticalValueShiftData (R : B.SharedCutoffMorseData χ)
    extends CriticalValueShiftData R where
  noNewOnAway : ∀ i z,
    z ∈ R.chartAwayParameters cutoffs i →
      R.separatedChartGradient cutoffs i (scale, z) ≠ 0

/-- The invertibility and compact-stability smallness requirements can be met
by one common positive value-separation scale. -/
theorem nonempty_stableCriticalValueShiftData
    (R : B.SharedCutoffMorseData χ) :
    Nonempty (StableCriticalValueShiftData R) := by
  obtain ⟨D⟩ := R.nonempty_disjointCriticalCutoffs
  obtain ⟨δ, hδ, hstable⟩ :=
    R.exists_uniform_valueSeparation_stabilityRadius D
  obtain ⟨ε, hε, hεδ, a, htwice, ha⟩ :=
    SmallVerticalAmplitude.exists_scaled_twice_K_lt_one_below
      (FiniteGlobalVerticalAmplitude.totalRaw (R.criticalValueRaw D))
      (FiniteGlobalVerticalAmplitude.contDiff_totalRaw
        (R.criticalValueRaw D) (R.criticalValueRaw_smooth D))
      (FiniteGlobalVerticalAmplitude.hasCompactSupport_totalRaw
        (R.criticalValueRaw D) (R.criticalValueRaw_compactSupport D))
      (FiniteGlobalVerticalAmplitude.totalRaw_collar_zero
        (R.criticalValueRaw D) (R.criticalValueRaw_collar_zero D)) hδ
  let T : CriticalValueShiftData R := {
    cutoffs := D
    scale := ε
    scale_pos := hε
    forward := a
    twice_K_lt_one := htwice
    forward_toFun := ha
    forward_eq_rank_on_core := by
      intro e v hv
      rw [show a.toFun v = ε *
          FiniteGlobalVerticalAmplitude.totalRaw (R.criticalValueRaw D) v by
        rw [ha]]
      rw [FiniteGlobalVerticalAmplitude.totalRaw_eq_on_core
        (R.criticalValueRaw D) (R.criticalEventCore D)
        (R.criticalValueRaw_noninterference D) e hv]
      rw [R.criticalValueRaw_eq_rank_on_core D e hv] }
  refine ⟨{
    toCriticalValueShiftData := T
    noNewOnAway := ?_ }⟩
  intro i z hz
  apply hstable
  · change |ε| < δ
    rw [abs_of_pos hε]
    exact hεδ
  · exact hz

namespace CriticalValueShiftData

variable {R : B.SharedCutoffMorseData χ}

/-- The inverse amplitude used for the second pullback. -/
def amplitude (S : CriticalValueShiftData R) :
    SmallVerticalAmplitude (n := n) :=
  S.forward.inverse S.twice_K_lt_one

/-- The cobordism after the value-separating deformation. -/
def output (S : CriticalValueShiftData R) : FramedLevelCobordism n :=
  S.amplitude.toVerticalAmplitude.pullback R.output

theorem amplitude_diffeomorph (S : CriticalValueShiftData R) :
    S.amplitude.diffeomorph = S.forward.diffeomorph.symm :=
  S.forward.inverse_diffeomorph S.twice_K_lt_one

theorem amplitude_diffeomorph_symm (S : CriticalValueShiftData R) :
    S.amplitude.diffeomorph.symm = S.forward.diffeomorph := by
  rw [S.amplitude_diffeomorph]
  rfl

/-- The image of an old critical center under the value-separating forward
diffeomorphism. -/
def shiftedCenter (S : CriticalValueShiftData R)
    (e : GlobalCriticalEvent R) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  S.forward.diffeomorph (R.criticalEventCenter e)

theorem shiftedCenter_time (S : CriticalValueShiftData R)
    (e : GlobalCriticalEvent R) :
    tcoord (S.shiftedCenter e) = R.shiftedCriticalTime S.scale e := by
  rw [shiftedCenter, SmallVerticalAmplitude.diffeomorph_apply,
    tcoord_verticalShift]
  rw [S.forward_eq_rank_on_core e _
    (R.criticalEventCenter_mem_core S.cutoffs e)]
  rfl

/-- The installed event centers have pairwise distinct times. -/
theorem shiftedCenter_time_injective (S : CriticalValueShiftData R) :
    Injective (fun e => tcoord (S.shiftedCenter e)) := by
  intro e f hef
  apply R.shiftedCriticalTime_injective S.scale_pos
  simpa only [S.shiftedCenter_time] using hef

theorem shiftedCenter_injective (S : CriticalValueShiftData R) :
    Injective S.shiftedCenter := by
  intro e f hef
  exact S.shiftedCenter_time_injective (congrArg tcoord hef)

/-- On the open protected core, the assembled forward amplitude is locally
the event's constant scaled rank. -/
theorem forward_eventuallyEq_rank_of_mem_openCore
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ ball (R.criticalEventCenter e) (S.cutoffs.radius e / 2)) :
    S.forward.toFun =ᶠ[nhds x]
      (fun _ => S.scale * R.criticalEventRank e) := by
  have hnhds : ball (R.criticalEventCenter e) (S.cutoffs.radius e / 2) ∈
      nhds x := Metric.isOpen_ball.mem_nhds hx
  filter_upwards [hnhds] with w hw
  exact S.forward_eq_rank_on_core e w (Metric.ball_subset_closedBall hw)

/-- Criticality is transported exactly at every point of an event's open
protected core. -/
theorem shifted_mem_timeCritical_iff_of_mem_openCore
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ ball (R.criticalEventCenter e) (S.cutoffs.radius e / 2)) :
    S.forward.diffeomorph x ∈ timeCritical S.output.G ↔
      x ∈ timeCritical R.output.G := by
  simpa [output, amplitude] using
    S.forward.forward_mem_inversePullback_timeCritical_iff_of_eventuallyEq
      S.twice_K_lt_one R.output
      (S.forward_eventuallyEq_rank_of_mem_openCore e hx)

/-- Every installed shifted center is an actual time-critical point of the
second output. -/
theorem shiftedCenter_mem_timeCritical
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R) :
    S.shiftedCenter e ∈ timeCritical S.output.G := by
  apply (S.shifted_mem_timeCritical_iff_of_mem_openCore e ?_).2
  · exact e.2 |> R.mem_criticalCenters_iff.mp |>.1
  · rw [mem_ball, dist_self]
    linarith [S.cutoffs.radius_pos e]

theorem shiftedCenter_mem_openMiddle
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R) :
    1 / 4 < tcoord (S.shiftedCenter e) ∧
      tcoord (S.shiftedCenter e) < 3 / 4 := by
  let x := R.criticalEventCenter e
  have hx := R.criticalEventCenter_mem_openMiddle e
  have hleft := S.forward.abs_apply_lt_sub_quarter hx.1
  have hright := S.forward.abs_apply_lt_threeQuarter_sub hx.2
  have hneg : -|S.forward x| ≤ S.forward x := neg_abs_le _
  have hpos : S.forward x ≤ |S.forward x| := le_abs_self _
  change 1 / 4 < tcoord (S.forward.diffeomorph x) ∧
    tcoord (S.forward.diffeomorph x) < 3 / 4
  rw [SmallVerticalAmplitude.diffeomorph_apply, tcoord_verticalShift]
  constructor <;> linarith

theorem shiftedCenter_mem_coreCriticalPoints
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R) :
    S.shiftedCenter e ∈ coreCriticalPoints S.output :=
  ⟨S.shiftedCenter_mem_timeCritical e,
    (S.shiftedCenter_mem_openMiddle e).1.le,
    (S.shiftedCenter_mem_openMiddle e).2.le⟩

/-! ## The complete two-stage surface charts -/

/-- A production IFT chart followed by both forward deformations. -/
def separatedChartParam (S : CriticalValueShiftData R) (i : I)
    (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  S.forward.diffeomorph (R.firstOutputParam i z)

/-- The actual time of the two-stage surface parameter is precisely the
one-parameter scalar family used in the compact stability argument. -/
theorem separatedChartParam_time
    (S : CriticalValueShiftData R) (i : I)
    (z : EuclideanSpace ℝ (Fin 2)) :
    tcoord (S.separatedChartParam i z) =
      R.separatedChartTimeUncurried S.cutoffs i (S.scale, z) := by
  rw [separatedChartParam, SmallVerticalAmplitude.diffeomorph_apply,
    tcoord_verticalShift, S.forward_toFun]
  rw [firstOutputParam, R.installedChartTime]
  rfl

/-- On every genuine chart domain, ambient criticality after both pullbacks is
exactly vanishing of the separated chart gradient. -/
theorem separatedChartParam_mem_timeCritical_iff_gradient_eq_zero
    (S : CriticalValueShiftData R) (i : I)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hdom : (B.chart i).domain ∈ nhds z) :
    S.separatedChartParam i z ∈ timeCritical S.output.G ↔
      R.separatedChartGradient S.cutoffs i (S.scale, z) = 0 := by
  let P := B.chart i
  let param : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin (n + 2)) := S.separatedChartParam i
  have hsmooth : ContDiff ℝ ∞ param := by
    exact S.forward.diffeomorph.contDiff.comp
      (R.forward.diffeomorph.contDiff.comp P.param_smooth)
  have hfiber : ∀ᶠ u in nhds z, S.output.G (param u) = 0 := by
    filter_upwards [hdom] with u hu
    rw [CriticalValueShiftData.output, VerticalAmplitude.pullback_G]
    change R.output.G
      (verticalShift S.amplitude
        (S.forward.diffeomorph (R.firstOutputParam i u))) = 0
    rw [← SmallVerticalAmplitude.diffeomorph_apply,
      S.amplitude_diffeomorph,
      S.forward.diffeomorph.symm_apply_apply]
    rw [FiniteIFTSurfaceCover.SharedCutoffMorseData.output,
      VerticalAmplitude.pullback_G]
    change C.G
      (verticalShift R.amplitude
        (R.forward.diffeomorph (P.param u))) = 0
    rw [← SmallVerticalAmplitude.diffeomorph_apply,
      R.amplitude_diffeomorph,
      R.forward.diffeomorph.symm_apply_apply]
    exact P.param_fiber u hu
  have hinjective : Injective (fderiv ℝ param z) := by
    have hfun : param = fun u =>
        S.amplitude.diffeomorph.symm
          (R.amplitude.diffeomorph.symm (P.param u)) := by
      funext u
      rw [S.amplitude_diffeomorph_symm, R.amplitude_diffeomorph_symm]
      rfl
    rw [hfun]
    have hinner :
        fderiv ℝ (fun u => R.amplitude.diffeomorph.symm (P.param u)) z =
          (fderiv ℝ R.amplitude.equiv.symm (P.param z)).comp
            (fderiv ℝ P.param z) := by
      exact ((R.amplitude.contDiff_equiv_symm.differentiable (by simp)
        (P.param z)).hasFDerivAt.comp z
          ((P.param_smooth.differentiable (by simp) z).hasFDerivAt)).fderiv
    have houter :
        fderiv ℝ
            (fun u => S.amplitude.diffeomorph.symm
              (R.amplitude.diffeomorph.symm (P.param u))) z =
          (fderiv ℝ S.amplitude.equiv.symm
              (R.amplitude.diffeomorph.symm (P.param z))).comp
            (fderiv ℝ
              (fun u => R.amplitude.diffeomorph.symm (P.param u)) z) := by
      exact ((S.amplitude.contDiff_equiv_symm.differentiable (by simp)
          (R.amplitude.diffeomorph.symm (P.param z))).hasFDerivAt.comp z
        (((R.amplitude.contDiff_equiv_symm.comp P.param_smooth).differentiable
          (by simp) z).hasFDerivAt)).fderiv
    rw [houter, hinner]
    exact (S.amplitude.fderiv_equiv_symm_injective
      (R.amplitude.diffeomorph.symm (P.param z))).comp
        ((R.amplitude.fderiv_equiv_symm_injective (P.param z)).comp
          (P.fderiv_param_injective hdom))
  have hcritical := surfaceParam_mem_timeCritical_iff_chartGradient_eq_zero
    S.output param z hsmooth hfiber hinjective
  have htime : (fun u => tcoord (param u)) =
      (fun u => R.separatedChartTimeUncurried S.cutoffs i (S.scale, u)) := by
    funext u
    simpa [param] using S.separatedChartParam_time i u
  rw [hcritical, R.separatedChartGradient_eq_chartGradient]
  rw [htime]

/-- The two successive global pullbacks preserve coverage by the original
finite compact chart cores. -/
theorem exists_separatedChartParameter_of_coreCritical
    (S : CriticalValueShiftData R)
    {v : EuclideanSpace ℝ (Fin (n + 2))}
    (hv : v ∈ coreCriticalPoints S.output) :
    ∃ i z, z ∈ B.core i ∧ S.separatedChartParam i z = v := by
  have hvfiber : v ∈ S.output.fiber :=
    coreCriticalPoints_subset_fiber S.output hv
  have hwfiber : S.amplitude.diffeomorph v ∈ R.output.fiber := by
    exact S.amplitude.verticalShift_mem_fiber hvfiber
  obtain ⟨i, z, hz, hparam⟩ :=
    B.exists_pullback_chart_parameter R.amplitude hwfiber
  refine ⟨i, z, hz, ?_⟩
  rw [separatedChartParam, ← S.amplitude_diffeomorph_symm]
  rw [firstOutputParam, ← R.amplitude_diffeomorph_symm]
  rw [hparam]
  exact S.amplitude.diffeomorph.symm_apply_apply v

/-! ## Transporting the installed standard Morse models -/

/-- The already constructed standard model belonging to the chosen chart
owner of an ambient event. -/
def ownerModel (_S : CriticalValueShiftData R)
    (e : GlobalCriticalEvent R) :
    StandardMorseEventAt R.output
      (R.center (R.criticalEventOwner e).1) :=
  R.installedStandardMorseEvent
    (R.criticalEventOwner e).1 (R.criticalEventOwner_mem e)

/-- A positive Morse-coordinate shrink whose entire parameter image lies in
the open protected cutoff core. -/
structure EventTransportShrink (S : CriticalValueShiftData R)
    (e : GlobalCriticalEvent R) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ (S.ownerModel e).radius
  param_mem_openCore : ∀ u, ‖u‖ < radius →
    (S.ownerModel e).param u ∈
      ball (R.criticalEventCenter e) (S.cutoffs.radius e / 2)

theorem nonempty_eventTransportShrink
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R) :
    Nonempty (EventTransportShrink S e) := by
  let M := S.ownerModel e
  have hcenter : M.param 0 = R.criticalEventCenter e := by
    rw [M.param_zero]
    exact R.criticalEventOwner_center e
  have htend : Tendsto M.param (nhds (0 : EuclideanSpace ℝ (Fin 2)))
      (nhds (R.criticalEventCenter e)) := by
    have hcont := M.param_smooth.continuousAt
    change Tendsto M.param (nhds (0 : EuclideanSpace ℝ (Fin 2)))
      (nhds (M.param 0)) at hcont
    rw [hcenter] at hcont
    exact hcont
  have hhalf : 0 < S.cutoffs.radius e / 2 := by
    linarith [S.cutoffs.radius_pos e]
  have hpre : M.param ⁻¹'
      ball (R.criticalEventCenter e) (S.cutoffs.radius e / 2) ∈ nhds 0 :=
    htend (ball_mem_nhds _ hhalf)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let r := min δ M.radius
  have hr : 0 < r := lt_min hδ M.radius_pos
  refine ⟨{
    radius := r
    radius_pos := hr
    radius_le := min_le_right _ _
    param_mem_openCore := ?_ }⟩
  intro u hu
  apply hball
  rw [mem_ball, dist_zero_right]
  exact hu.trans_le (min_le_left _ _)

/-- A fixed choice of the cutoff-compatible local radius. -/
def eventTransportShrink (S : CriticalValueShiftData R)
    (e : GlobalCriticalEvent R) : EventTransportShrink S e :=
  (S.nonempty_eventTransportShrink e).some

/-- The old event parameter followed by the new forward diffeomorphism. -/
def transportedParam (S : CriticalValueShiftData R)
    (e : GlobalCriticalEvent R)
    (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  S.forward.diffeomorph ((S.ownerModel e).param u)

@[simp] theorem transportedParam_zero
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R) :
    S.transportedParam e 0 = S.shiftedCenter e := by
  rw [transportedParam, (S.ownerModel e).param_zero, shiftedCenter]
  exact congrArg S.forward.diffeomorph (R.criticalEventOwner_center e)

theorem transportedParam_fiber
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R)
    (u : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ < (S.eventTransportShrink e).radius) :
    S.output.G (S.transportedParam e u) = 0 := by
  let M := S.ownerModel e
  have huM : ‖u‖ < M.radius :=
    hu.trans_le (S.eventTransportShrink e).radius_le
  rw [output, VerticalAmplitude.pullback_G]
  change R.output.G
    (verticalShift S.amplitude
      (S.forward.diffeomorph (M.param u))) = 0
  rw [← SmallVerticalAmplitude.diffeomorph_apply,
    S.amplitude_diffeomorph,
    S.forward.diffeomorph.symm_apply_apply]
  exact M.param_fiber u huM

theorem transportedParam_time_model
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R)
    (u : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ < (S.eventTransportShrink e).radius) :
    tcoord (S.transportedParam e u) =
      tcoord (S.shiftedCenter e) +
        morseQuadratic (S.ownerModel e).index (u 0, u 1) := by
  let M := S.ownerModel e
  have huM : ‖u‖ < M.radius :=
    hu.trans_le (S.eventTransportShrink e).radius_le
  have hopen := (S.eventTransportShrink e).param_mem_openCore u hu
  have hcore : M.param u ∈ R.criticalEventCore S.cutoffs e :=
    Metric.ball_subset_closedBall hopen
  rw [transportedParam, SmallVerticalAmplitude.diffeomorph_apply,
    tcoord_verticalShift,
    S.forward_eq_rank_on_core e (M.param u) hcore,
    M.time_model u huM,
    S.shiftedCenter_time, shiftedCriticalTime]
  have hcenterTime :
      tcoord (R.center (R.criticalEventOwner e).1) =
        tcoord (R.criticalEventCenter e) :=
    congrArg tcoord (R.criticalEventOwner_center e)
  rw [hcenterTime]
  ring

theorem transportedParam_critical_model
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R)
    (u : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ < (S.eventTransportShrink e).radius) :
    (S.transportedParam e u ∈ timeCritical S.output.G ↔ u = 0) := by
  let M := S.ownerModel e
  have huM : ‖u‖ < M.radius :=
    hu.trans_le (S.eventTransportShrink e).radius_le
  have hopen := (S.eventTransportShrink e).param_mem_openCore u hu
  exact (S.shifted_mem_timeCritical_iff_of_mem_openCore e hopen).trans
    (M.critical_model u huM)

/-- The transported parameter remains locally onto the new zero fiber, even
after shrinking it inside the protected cutoff core. -/
theorem transportedParam_covers_fiber
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R) :
    ∃ ε > 0, ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v (S.shiftedCenter e) < ε →
      S.output.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2),
        ‖u‖ < (S.eventTransportShrink e).radius ∧
          S.transportedParam e u = v := by
  let p := (R.criticalEventOwner e).1
  let hp : p ∈ R.criticalParameters := R.criticalEventOwner_mem e
  let T := S.eventTransportShrink e
  obtain ⟨ε₀, hε₀, hcover⟩ :=
    R.covers_fiber_within_morseRadius p hp T.radius_pos
  have hac : S.amplitude.diffeomorph (S.shiftedCenter e) = R.center p := by
    rw [S.amplitude_diffeomorph, shiftedCenter, ← R.criticalEventOwner_center e]
    exact S.forward.diffeomorph.symm_apply_apply _
  have htend : Tendsto (fun v => S.amplitude.diffeomorph v)
      (nhds (S.shiftedCenter e)) (nhds (R.center p)) := by
    rw [← hac]
    exact S.amplitude.diffeomorph.continuous.continuousAt
  have hnear : (fun v => S.amplitude.diffeomorph v) ⁻¹'
      ball (R.center p) ε₀ ∈ nhds (S.shiftedCenter e) :=
    htend (ball_mem_nhds _ hε₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ε, hε, ?_⟩
  intro v hv hzero
  have hvball : v ∈ ball (S.shiftedCenter e) ε := by
    simpa [mem_ball] using hv
  have haBall : S.amplitude.diffeomorph v ∈ ball (R.center p) ε₀ :=
    hball hvball
  have haDist : dist (S.amplitude.diffeomorph v) (R.center p) < ε₀ := by
    simpa [mem_ball] using haBall
  have haZero : R.output.G (S.amplitude.diffeomorph v) = 0 := by
    simpa [output, VerticalAmplitude.pullback_G,
      SmallVerticalAmplitude.diffeomorph_apply] using hzero
  obtain ⟨u, hu, hparam⟩ := hcover (S.amplitude.diffeomorph v) haDist haZero
  refine ⟨u, hu, ?_⟩
  change S.forward.diffeomorph (R.criticalAmbientParam p hp u) = v
  rw [hparam, ← S.amplitude_diffeomorph_symm]
  exact S.amplitude.diffeomorph.symm_apply_apply v

/-- A genuine standard Morse event at every value-separated center. -/
def transportedStandardMorseEvent
    (S : CriticalValueShiftData R) (e : GlobalCriticalEvent R) :
    StandardMorseEventAt S.output (S.shiftedCenter e) where
  index := (S.ownerModel e).index
  radius := (S.eventTransportShrink e).radius
  radius_pos := (S.eventTransportShrink e).radius_pos
  param := S.transportedParam e
  param_smooth := by
    exact S.forward.diffeomorph.contDiff.contDiffAt.comp 0
      (S.ownerModel e).param_smooth
  param_zero := S.transportedParam_zero e
  param_fiber := S.transportedParam_fiber e
  time_model := S.transportedParam_time_model e
  critical_model := S.transportedParam_critical_model e
  covers_fiber := S.transportedParam_covers_fiber e

end CriticalValueShiftData

namespace StableCriticalValueShiftData

variable {R : B.SharedCutoffMorseData χ}

/-- Compact stability away from the event cores and exact local transport
inside them leave no critical points besides the shifted old centers. -/
theorem coreCriticalPoints_subset_range_shiftedCenter
    (S : StableCriticalValueShiftData R) :
    coreCriticalPoints S.toCriticalValueShiftData.output ⊆
      Set.range S.toCriticalValueShiftData.shiftedCenter := by
  let T := S.toCriticalValueShiftData
  intro v hv
  obtain ⟨i, z, hzcore, hzv⟩ :=
    T.exists_separatedChartParameter_of_coreCritical hv
  have hdom : (B.chart i).domain ∈ nhds z :=
    (B.domain_open i).mem_nhds (B.core_subset_domain i hzcore)
  have hvparam : T.separatedChartParam i z ∈ timeCritical T.output.G := by
    rw [hzv]
    exact hv.1
  by_cases hprotected : z ∈ R.chartProtectedParameters T.cutoffs i
  · obtain ⟨e, heball⟩ := Set.mem_iUnion.mp hprotected
    have hxcrit : R.firstOutputParam i z ∈ timeCritical R.output.G := by
      exact (T.shifted_mem_timeCritical_iff_of_mem_openCore e heball).1
        (by simpa [CriticalValueShiftData.separatedChartParam] using hvparam)
    have hecore : R.firstOutputParam i z ∈
        closedBall (R.criticalEventCenter e) (T.cutoffs.radius e / 2) :=
      Metric.ball_subset_closedBall heball
    have hxmiddle : R.firstOutputParam i z ∈
        tcoord ⁻¹' Ioo (1 / 4 : ℝ) (3 / 4 : ℝ) :=
      T.cutoffs.support_subset_middle e
        (T.cutoffs.core_subset_support e hecore)
    have hxcore : R.firstOutputParam i z ∈ coreCriticalPoints R.output :=
      ⟨hxcrit, hxmiddle.1.le, hxmiddle.2.le⟩
    let f : GlobalCriticalEvent R :=
      ⟨R.firstOutputParam i z, R.mem_criticalCenters_iff.mpr hxcore⟩
    have hfe : f = e := by
      by_contra hne
      have hxf : R.firstOutputParam i z ∈
          ball (R.criticalEventCenter f) (T.cutoffs.radius f) := by
        change dist (R.firstOutputParam i z) (R.firstOutputParam i z) <
          T.cutoffs.radius f
        simpa using T.cutoffs.radius_pos f
      have hxe : R.firstOutputParam i z ∈
          ball (R.criticalEventCenter e) (T.cutoffs.radius e) :=
        T.cutoffs.core_subset_support e hecore
      exact Set.disjoint_left.1
        (T.cutoffs.pairwise_disjoint_support hne) hxf hxe
    have hxcenter :
        R.firstOutputParam i z = R.criticalEventCenter e := by
      change R.criticalEventCenter f = R.criticalEventCenter e
      rw [hfe]
    refine ⟨e, ?_⟩
    rw [← hzv, CriticalValueShiftData.separatedChartParam,
      hxcenter, CriticalValueShiftData.shiftedCenter]
  · have hzaway : z ∈ R.chartAwayParameters T.cutoffs i :=
      ⟨hzcore, hprotected⟩
    have hgradient :
        R.separatedChartGradient T.cutoffs i (T.scale, z) = 0 :=
      (T.separatedChartParam_mem_timeCritical_iff_gradient_eq_zero i hdom).1
        hvparam
    exact (S.noNewOnAway i z hzaway hgradient).elim

/-- Exact duplicate-free description of the new compact critical locus. -/
theorem range_shiftedCenter_eq_coreCriticalPoints
    (S : StableCriticalValueShiftData R) :
    Set.range S.toCriticalValueShiftData.shiftedCenter =
      coreCriticalPoints S.toCriticalValueShiftData.output := by
  apply Set.Subset.antisymm
  · rintro v ⟨e, rfl⟩
    exact S.toCriticalValueShiftData.shiftedCenter_mem_coreCriticalPoints e
  · exact S.coreCriticalPoints_subset_range_shiftedCenter

/-- The stable two-stage construction is a complete Morse atlas: transported
models cover every critical point, and the rank shifts separate all times. -/
theorem toMorseAtlas (S : StableCriticalValueShiftData R) :
    MorseAtlas S.toCriticalValueShiftData.output where
  localModel := by
    intro v hv
    rw [← S.range_shiftedCenter_eq_coreCriticalPoints] at hv
    rcases hv with ⟨e, rfl⟩
    exact ⟨S.toCriticalValueShiftData.transportedStandardMorseEvent e⟩
  distinct_times := by
    intro v hv w hw hvw
    rw [← S.range_shiftedCenter_eq_coreCriticalPoints] at hv hw
    rcases hv with ⟨e, rfl⟩
    rcases hw with ⟨f, rfl⟩
    exact congrArg S.toCriticalValueShiftData.shiftedCenter
      (S.toCriticalValueShiftData.shiftedCenter_time_injective hvw)

/-- The final finite chronological Morse-position package. -/
def toMorsePosition (S : StableCriticalValueShiftData R) :
    MorsePosition S.toCriticalValueShiftData.output :=
  S.toMorseAtlas.toMorsePosition

/-- A canonical stable second-stage choice for a fixed shared-cutoff Morse
construction. -/
def chosen (R : B.SharedCutoffMorseData χ) :
    StableCriticalValueShiftData R :=
  (R.nonempty_stableCriticalValueShiftData).some

/-- A fixed shared-cutoff construction therefore produces an actual finite
Morse position after value separation. -/
def chosenMorsePosition (R : B.SharedCutoffMorseData χ) :
    MorsePosition (chosen R).toCriticalValueShiftData.output :=
  (chosen R).toMorsePosition

end StableCriticalValueShiftData

/-- End-to-end existence from any finite production IFT cover: one global
shared-cutoff deformation followed by a stable value-separating deformation
admits a finite Morse position with exact critical centers. -/
theorem exists_valueSeparatedMorsePosition
    (B : FiniteIFTSurfaceCover C I) :
    ∃ a b : ℝ, ∃ U : Set (EuclideanSpace ℝ (Fin (n + 2))),
      ∃ χ : SmoothCutoff (compactInteriorFiber C a b) U,
        ∃ R : B.SharedCutoffMorseData χ,
          ∃ S : StableCriticalValueShiftData R,
            Nonempty (MorsePosition S.toCriticalValueShiftData.output) := by
  obtain ⟨a, b, U, χ, _ha, _hab, _hb, _hU, hR⟩ :=
    exists_globalCutoffMorseData B
  obtain ⟨R⟩ := hR
  obtain ⟨S⟩ := R.nonempty_stableCriticalValueShiftData
  exact ⟨a, b, U, χ, R, S, ⟨S.toMorsePosition⟩⟩

end FiniteIFTSurfaceCover.SharedCutoffMorseData

end Submission
