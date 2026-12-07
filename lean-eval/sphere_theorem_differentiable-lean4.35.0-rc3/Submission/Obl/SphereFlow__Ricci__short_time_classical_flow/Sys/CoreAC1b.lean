import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1a
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1b
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC1a

/-!
# Group C1b — density, weights, the reference integral, energies, `dpart`

Group C1b of the §4 toolkit (assembled in `Sys/CoreA.lean`); `d`-dimensional version of o071's
`An/CoreAC1b.lean` (same names and statements, with `Rn d` in place of `ℝ²`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}
namespace CA

/-! ### Euclidean helpers -/

/-- A function continuous on an open set `U` and vanishing outside a compact `K ⊆ U` is
continuous. -/
theorem c1b_continuous_of_on {U : Set (Rn d)} (hU : IsOpen U) {F : Rn d → ℝ} (hF : ContinuousOn F U)
    {K : Set (Rn d)} (hK : IsCompact K) (hKU : K ⊆ U) (h0 : ∀ z ∉ K, F z = 0) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ U
  · exact hF.continuousAt (hU.mem_nhds hz)
  · have hzK : z ∉ K := fun h => hz (hKU h)
    have hev : (fun _ : Rn d => (0 : ℝ)) =ᶠ[𝓝 z] F := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
      exact (h0 y hy).symm
    exact continuousAt_const.congr hev

/-- A function continuous on an open set `U` and vanishing outside a compact `K ⊆ U` is
integrable. -/
theorem c1b_integrable_of_on {U : Set (Rn d)} (hU : IsOpen U) {F : Rn d → ℝ} (hF : ContinuousOn F U)
    {K : Set (Rn d)} (hK : IsCompact K) (hKU : K ⊆ U) (h0 : ∀ z ∉ K, F z = 0) : Integrable F :=
  (c1b_continuous_of_on hU hF hK hKU h0).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK h0)

section Atlas

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

/-! ### Atlas helpers -/

omit [CompactSpace M] [T2Space M] in
theorem c1b_σ_eq_zero_of_notMem {i : A.ι} {x : M} (hx : x ∉ (A.ch i).source) : A.σ i x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (A.σ_supp i h)

omit [CompactSpace M] [T2Space M] in
theorem c1b_σ_symm_eq_zero {i : A.ι} {z : Rn d} (hz : z ∈ (A.ch i).target)
    (hzK : z ∉ (A.ch i) '' tsupport (A.σ i)) : A.σ i ((A.ch i).symm z) = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem => hzK ⟨_, hmem, (A.ch i).right_inv hz⟩

theorem c1b_K_compact (i : A.ι) : IsCompact ((A.ch i) '' tsupport (A.σ i)) :=
  isCompact_image_chart A i (isCompact_tsupport_σ A i) (A.σ_supp i)

theorem c1b_K_sub (i : A.ι) : (A.ch i) '' tsupport (A.σ i) ⊆ (A.ch i).target :=
  image_chart_subset_target A i (A.σ_supp i)

/-! ### Density and weights -/

theorem dens_nonneg (i : A.ι) (z : Rn d) : 0 ≤ A.dens i z := by
  unfold Atlas.dens
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
  · exact le_rfl

theorem dens_bounds (i : A.ι) {K : Set (Rn d)} (hK : IsCompact K) (hKt : K ⊆ (A.ch i).target) :
    ∃ c D : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ A.dens i z ∧ A.dens i z ≤ D := by
  have hc : ContinuousOn (A.dens i) K := (dens_smooth A i).continuousOn.mono hKt
  rcases K.eq_empty_or_nonempty with h | hne
  · exact ⟨1, 0, one_pos, by simp [h]⟩
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨z1, hz1, hmax⟩ := hK.exists_isMaxOn hne hc
  exact ⟨A.dens i z0, A.dens i z1, dens_pos A i z0 (hKt hz0),
    fun z hz => ⟨isMinOn_iff.mp hmin z hz, isMaxOn_iff.mp hmax z hz⟩⟩

theorem wt_nonneg (i : A.ι) (z : Rn d) : 0 ≤ A.wt i z := by
  unfold Atlas.wt Atlas.ext0
  exact Set.indicator_nonneg (fun y _ => mul_nonneg (sq_nonneg _) (dens_nonneg A i y)) z

theorem wt_SC (i : A.ι) : SC (A.wt i) := by
  unfold Atlas.wt
  refine ext0_SC A i ?_ (c1b_K_compact A i) (c1b_K_sub A i) ?_
  · exact ((A.σ_smooth i i).pow 2).mul (dens_smooth A i)
  · intro z hz hzK
    simp [c1b_σ_symm_eq_zero A hz hzK]

theorem wt_eq_zero (i : A.ι) {z : Rn d} (hz : z ∉ (A.ch i) '' tsupport (A.σ i)) : A.wt i z = 0 := by
  unfold Atlas.wt Atlas.ext0
  by_cases ht : z ∈ (A.ch i).target
  · rw [Set.indicator_of_mem ht, c1b_σ_symm_eq_zero A ht hz]
    simp
  · exact Set.indicator_of_notMem ht _

/-! ### The reference integral -/

omit [CompactSpace M] [T2Space M] in
theorem c1b_integral_zero : A.integral (fun _ => 0) = 0 := by
  simp [Atlas.integral, Atlas.ext0]

theorem integral_finset_sum {ι' : Type*} (s : Finset ι') {f : ι' → M → ℝ}
    (hf : ∀ l ∈ s, Continuous (f l)) :
    A.integral (fun x => ∑ l ∈ s, f l x) = ∑ l ∈ s, A.integral (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using c1b_integral_zero A
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ l ∈ s, Continuous (f l) := fun l hl => hf l (Finset.mem_insert_of_mem hl)
    have hcs : Continuous (fun x => ∑ l ∈ s, f l x) := continuous_finsetSum s hfs
    have heq : (fun x => ∑ l ∈ insert a s, f l x) = f a + fun x => ∑ l ∈ s, f l x := by
      funext x
      simp [Finset.sum_insert ha]
    rw [heq, integral_add A _ _ hfa hcs, ih hfs, Finset.sum_insert ha]

theorem integral_sq_sum_le {ι' : Type*} (s : Finset ι') {f : ι' → M → ℝ}
    (hf : ∀ l ∈ s, Continuous (f l)) :
    A.integral (fun x => (∑ l ∈ s, f l x) ^ 2) ≤
      s.card * ∑ l ∈ s, A.integral (fun x => (f l x) ^ 2) := by
  have hc1 : Continuous (fun x => (∑ l ∈ s, f l x) ^ 2) := (continuous_finsetSum s hf).pow 2
  have hc2 : ∀ l ∈ s, Continuous (fun x => (f l x) ^ 2) := fun l hl => (hf l hl).pow 2
  have hc3 : Continuous (fun x => ∑ l ∈ s, (f l x) ^ 2) := continuous_finsetSum s hc2
  calc A.integral (fun x => (∑ l ∈ s, f l x) ^ 2)
      ≤ A.integral ((s.card : ℝ) • fun x => ∑ l ∈ s, (f l x) ^ 2) := by
        apply integral_mono A _ _ hc1 (hc3.const_smul _)
        intro x
        simp only [Pi.smul_apply, smul_eq_mul]
        exact sq_sum_le_card_mul_sum_sq
    _ = s.card * ∑ l ∈ s, A.integral (fun x => (f l x) ^ 2) := by
        rw [integral_smul, integral_finset_sum A s hc2]

theorem integral_sq_sub_le {f g : M → ℝ} (hf : Continuous f) (hg : Continuous g) :
    A.integral (fun x => (f x - g x) ^ 2) ≤
      2 * A.integral (fun x => (f x) ^ 2) + 2 * A.integral (fun x => (g x) ^ 2) := by
  have h1 : Continuous (fun x => (f x - g x) ^ 2) := (hf.sub hg).pow 2
  have hf2 : Continuous (fun x => (f x) ^ 2) := hf.pow 2
  have hg2 : Continuous (fun x => (g x) ^ 2) := hg.pow 2
  calc A.integral (fun x => (f x - g x) ^ 2)
      ≤ A.integral ((2 : ℝ) • (fun x => (f x) ^ 2) + (2 : ℝ) • (fun x => (g x) ^ 2)) := by
        apply integral_mono A _ _ h1 ((hf2.const_smul _).add (hg2.const_smul _))
        intro x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg (f x + g x)]
    _ = _ := by
        rw [integral_add A _ _ (hf2.const_smul _) (hg2.const_smul _), integral_smul,
          integral_smul]

/-- The `L²` norm of a function supported in a compact subset of a chart is bounded by its
unweighted `L²` norm in the chart. -/
theorem integral_sq_le_Nm (l : A.ι) {L : Set M} (hL : IsCompact L) (hLs : L ⊆ (A.ch l).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : M → ℝ, Continuous g → (∀ x ∉ L, g x = 0) →
      A.integral (fun x => (g x) ^ 2) ≤ C * Nm 0 (A.ext0 l (A.hat l g)) := by
  have hK : IsCompact ((A.ch l) '' L) := isCompact_image_chart A l hL hLs
  have hKt : (A.ch l) '' L ⊆ (A.ch l).target := image_chart_subset_target A l hLs
  obtain ⟨c, D, -, hcD⟩ := dens_bounds A l hK hKt
  refine ⟨max D 0, le_max_right _ _, fun g hg h0 => ?_⟩
  have hvan : ∀ z ∉ (A.ch l) '' L, A.ext0 l (A.hat l g) z = 0 := by
    intro z hz
    unfold Atlas.ext0
    by_cases ht : z ∈ (A.ch l).target
    · rw [Set.indicator_of_mem ht]
      show g ((A.ch l).symm z) = 0
      exact h0 _ fun hmem => hz ⟨_, hmem, (A.ch l).right_inv ht⟩
    · exact Set.indicator_of_notMem ht _
  have hcont : Continuous (A.ext0 l (A.hat l g)) := by
    refine c1b_continuous_of_on (A.ch l).open_target ?_ hK hKt hvan
    refine (hg.comp_continuousOn (A.ch l).continuousOn_symm).congr ?_
    intro z hz
    simp [Atlas.ext0, Atlas.hat, Set.indicator_of_mem hz]
  have htsupp : tsupport (fun x => (g x) ^ 2) ⊆ (A.ch l).source := by
    refine (closure_minimal ?_ hL.isClosed).trans hLs
    intro x hx
    by_contra hxL
    exact hx (by simp [h0 x hxL])
  rw [integral_eq_chart A l (fun x => (g x) ^ 2) (hg.pow 2) htsupp, Nm_zero_eq,
    ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_of_nonneg
  · refine ae_of_all _ fun z => ?_
    exact Set.indicator_nonneg (fun y _ => mul_nonneg (sq_nonneg _) (dens_nonneg A l y)) z
  · refine Continuous.integrable_of_hasCompactSupport (continuous_const.mul (hcont.pow 2)) ?_
    exact HasCompactSupport.intro hK fun z hz => by simp [hvan z hz]
  · refine ae_of_all _ fun z => ?_
    show A.ext0 l (fun z => g ((A.ch l).symm z) ^ 2 * A.dens l z) z ≤
      max D 0 * (A.ext0 l (A.hat l g) z) ^ 2
    unfold Atlas.ext0
    by_cases ht : z ∈ (A.ch l).target
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      show g ((A.ch l).symm z) ^ 2 * A.dens l z ≤ max D 0 * g ((A.ch l).symm z) ^ 2
      by_cases hzK : z ∈ (A.ch l) '' L
      · have hd : A.dens l z ≤ max D 0 := (hcD z hzK).2.trans (le_max_left _ _)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      · have : g ((A.ch l).symm z) = 0 :=
          h0 _ fun hmem => hzK ⟨_, hmem, (A.ch l).right_inv ht⟩
        simp [this]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      simp

/-! ### Helpers on `dpart` -/

theorem c1b_dpart_smooth (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) {f : M → ℝ} (hf : A.Smooth f) :
    A.Smooth (A.dpart i wd f) := by
  intro k
  have hpd : ContDiffOn ℝ ∞ (pd wd (A.hat i f)) (A.ch i).target :=
    pd_contDiffOn wd (A.ch i).open_target (hf i)
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  by_cases hyi : (A.ch k).symm y ∈ (A.ch i).source
  · have hdom : (A.ch k).target ∩ (A.ch k).symm ⁻¹' (A.ch i).source ∈ 𝓝 y :=
      (isOpen_dom A k i).mem_nhds ⟨hy, hyi⟩
    have h1 : ContDiffOn ℝ ∞ (fun y => A.hat k (A.σ i) y * pd wd (A.hat i f) (A.tr k i y))
        ((A.ch k).target ∩ (A.ch k).symm ⁻¹' (A.ch i).source) := by
      refine ((A.σ_smooth k i).mono inter_subset_left).mul ?_
      exact hpd.comp (tr_contDiffOn A k i) (fun z hz => (tr_mapsTo A k i hz).1)
    have h2 : (A.dpart i wd f ∘ (A.ch k).symm) =ᶠ[𝓝 y]
        (fun y => A.hat k (A.σ i) y * pd wd (A.hat i f) (A.tr k i y)) :=
      Eventually.of_forall fun _ => rfl
    exact (h1.contDiffAt hdom).congr_of_eventuallyEq h2
  · have hyt : (A.ch k).symm y ∉ tsupport (A.σ i) := fun h => hyi (A.σ_supp i h)
    have h0 := σ_hat_eventually_zero A hy hyt
    have h2 : (A.dpart i wd f ∘ (A.ch k).symm) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h0] with z hz
      have hz' : A.σ i ((A.ch k).symm z) = 0 := hz
      show A.σ i ((A.ch k).symm z) * _ = 0
      rw [hz', zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h2

theorem c1b_dpart_continuous (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) {f : M → ℝ}
    (hf : A.Smooth f) : Continuous (A.dpart i wd f) :=
  smooth_continuous A (c1b_dpart_smooth A i wd hf)

omit [CompactSpace M] [T2Space M] in
theorem c1b_dpart_sum (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) {ι' : Type*} (s : Finset ι')
    {g : ι' → M → ℝ} (hg : ∀ l ∈ s, A.Smooth (g l)) :
    A.dpart i wd (fun x => ∑ l ∈ s, g l x) = fun x => ∑ l ∈ s, A.dpart i wd (g l) x := by
  funext x
  by_cases hx : x ∈ (A.ch i).source
  · have hz : A.ch i x ∈ (A.ch i).target := (A.ch i).map_source hx
    show A.σ i x * pd wd (A.hat i (fun x => ∑ l ∈ s, g l x)) (A.ch i x) =
      ∑ l ∈ s, A.σ i x * pd wd (A.hat i (g l)) (A.ch i x)
    rw [← Finset.mul_sum]
    congr 1
    exact pd_sum_on s wd (A.ch i).open_target (f := fun l => A.hat i (g l))
      (fun l hl => hg l hl i) hz
  · simp [Atlas.dpart, c1b_σ_eq_zero_of_notMem A hx]

omit [CompactSpace M] [T2Space M] in
theorem c1b_dpart_sub (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) {f g : M → ℝ} (hf : A.Smooth f)
    (hg : A.Smooth g) (x : M) :
    A.dpart i wd (fun x => f x - g x) x = A.dpart i wd f x - A.dpart i wd g x := by
  by_cases hx : x ∈ (A.ch i).source
  · have hz : A.ch i x ∈ (A.ch i).target := (A.ch i).map_source hx
    show A.σ i x * pd wd (A.hat i (fun x => f x - g x)) (A.ch i x) =
      A.σ i x * pd wd (A.hat i f) (A.ch i x) - A.σ i x * pd wd (A.hat i g) (A.ch i x)
    rw [← mul_sub]
    congr 1
    exact pd_sub_on wd (A.ch i).open_target (f := A.hat i f) (g := A.hat i g) (hf i) (hg i) hz
  · simp [Atlas.dpart, c1b_σ_eq_zero_of_notMem A hx]

omit [CompactSpace M] [T2Space M] in
theorem c1b_dpart_symm (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) (f : M → ℝ) {z : Rn d}
    (hz : z ∈ (A.ch i).target) :
    A.dpart i wd f ((A.ch i).symm z) = A.σ i ((A.ch i).symm z) * pd wd (A.hat i f) z := by
  unfold Atlas.dpart pd
  rw [(A.ch i).right_inv hz]

omit [CompactSpace M] [T2Space M] in
theorem c1b_tsupport_dpart_sq (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) (f : M → ℝ) :
    tsupport ((A.dpart i wd f) ^ 2) ⊆ (A.ch i).source := by
  refine (closure_mono ?_).trans (A.σ_supp i)
  intro x hx
  rw [Function.mem_support] at hx ⊢
  intro h0
  apply hx
  simp [Atlas.dpart, h0]

theorem c1b_integrable_wt_mul (i : A.ι) {F : Rn d → ℝ} (hF : ContinuousOn F (A.ch i).target) :
    Integrable (fun z => A.wt i z * F z) := by
  refine c1b_integrable_of_on (A.ch i).open_target ?_ (c1b_K_compact A i) (c1b_K_sub A i) ?_
  · exact (wt_SC A i).1.continuous.continuousOn.mul hF
  · intro z hz
    simp [wt_eq_zero A i hz]

theorem c1b_integral_dpart_sq (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) {f : M → ℝ}
    (hf : A.Smooth f) :
    A.integral ((A.dpart i wd f) ^ 2) = ∫ z, A.wt i z * (pd wd (A.hat i f) z) ^ 2 := by
  rw [integral_eq_chart A i _ ((c1b_dpart_continuous A i wd hf).pow 2)
    (c1b_tsupport_dpart_sq A i wd f)]
  congr 1
  funext z
  unfold Atlas.wt Atlas.ext0
  by_cases ht : z ∈ (A.ch i).target
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    simp only [Pi.pow_apply]
    rw [c1b_dpart_symm A i wd f ht]
    ring
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
    simp

/-! ### Energies -/

theorem energy_nonneg' (k : ℕ) (f : M → ℝ) : 0 ≤ A.energy k f := by
  unfold Atlas.energy
  refine Finset.sum_nonneg fun i _ => MeasureTheory.integral_nonneg fun z => ?_
  exact mul_nonneg (wt_nonneg A i z) (Finset.sum_nonneg fun j _ => hs2_nonneg j _ z)

theorem energy_zero' (f : M → ℝ) (hf : Continuous f) : A.energy 0 f = A.integral (f ^ 2) := by
  have hcont : ∀ i ∈ (Finset.univ : Finset A.ι), Continuous (A.σ i ^ 2 * f ^ 2) :=
    fun i _ => ((σ_continuous A i).pow 2).mul (hf.pow 2)
  have hsum : f ^ 2 = fun x => ∑ i, (A.σ i ^ 2 * f ^ 2) x := by
    funext x
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [← Finset.sum_mul, A.σ_sum x, one_mul]
  rw [hsum, integral_finset_sum A _ hcont]
  unfold Atlas.energy
  refine Finset.sum_congr rfl fun i _ => ?_
  have htsupp : tsupport (A.σ i ^ 2 * f ^ 2) ⊆ (A.ch i).source := by
    refine (closure_mono ?_).trans (A.σ_supp i)
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  rw [integral_eq_chart A i _ (hcont i (Finset.mem_univ _)) htsupp]
  congr 1
  funext z
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, hs2_zero]
  unfold Atlas.wt Atlas.ext0
  by_cases ht : z ∈ (A.ch i).target
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    simp only [Atlas.hat, Function.comp, Pi.mul_apply, Pi.pow_apply]
    ring
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
    simp

theorem energy_eq' (k : ℕ) (f : M → ℝ) (hf : A.Smooth f) :
    A.energy k f = ∑ i, ∑ j ∈ Finset.range (k + 1), ∑ wd : Fin j → Fin d,
      A.integral ((A.dpart i wd f) ^ 2) := by
  unfold Atlas.energy
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpd : ∀ (j : ℕ) (wd : Fin j → Fin d),
      ContinuousOn (fun z => (pd wd (A.hat i f) z) ^ 2) (A.ch i).target :=
    fun j wd => ((pd_contDiffOn wd (A.ch i).open_target (hf i)).continuousOn).pow 2
  have h1 : (fun z => A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i f) z) =
      fun z => ∑ j ∈ Finset.range (k + 1), ∑ wd : Fin j → Fin d,
        A.wt i z * (pd wd (A.hat i f) z) ^ 2 := by
    funext z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hs2, Finset.mul_sum]
    rfl
  rw [h1, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun wd _ => ?_
      rw [c1b_integral_dpart_sq A i wd hf]
    · intro wd _
      exact c1b_integrable_wt_mul A i (hpd j wd)
  · intro j _
    exact MeasureTheory.integrable_finsetSum _ fun wd _ => c1b_integrable_wt_mul A i (hpd j wd)

theorem energy_mono' {k k' : ℕ} (h : k ≤ k') (f : M → ℝ) (hf : A.Smooth f) :
    A.energy k f ≤ A.energy k' f := by
  rw [energy_eq' A k f hf, energy_eq' A k' f hf]
  refine Finset.sum_le_sum fun i _ => ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega)) ?_
  intro j _ _
  exact Finset.sum_nonneg fun wd _ => integral_nonneg A _ fun x => by
    rw [Pi.pow_apply]
    exact sq_nonneg _

omit [CompactSpace M] [T2Space M] in
theorem c1b_sum_swap {ι' : Type*} (s : Finset ι') (m : ℕ)
    (X : ι' → A.ι → (j : ℕ) → (Fin j → Fin d) → ℝ) :
    ∑ i, ∑ j ∈ Finset.range (m + 1), ∑ wd : Fin j → Fin d, ∑ l ∈ s, X l i j wd =
      ∑ l ∈ s, ∑ i, ∑ j ∈ Finset.range (m + 1), ∑ wd : Fin j → Fin d, X l i j wd := by
  calc _ = ∑ i, ∑ j ∈ Finset.range (m + 1), ∑ l ∈ s, ∑ wd : Fin j → Fin d, X l i j wd :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ l ∈ s, ∑ j ∈ Finset.range (m + 1), ∑ wd : Fin j → Fin d, X l i j wd :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem energy_sum_le {ι' : Type*} (s : Finset ι') {g : ι' → M → ℝ}
    (hg : ∀ l ∈ s, A.Smooth (g l)) (m : ℕ) :
    A.energy m (fun x => ∑ l ∈ s, g l x) ≤ s.card * ∑ l ∈ s, A.energy m (g l) := by
  have key : ∀ (i : A.ι) (j : ℕ) (wd : Fin j → Fin d),
      A.integral ((A.dpart i wd (fun x => ∑ l ∈ s, g l x)) ^ 2) ≤
        s.card * ∑ l ∈ s, A.integral ((A.dpart i wd (g l)) ^ 2) := by
    intro i j wd
    have heq : (A.dpart i wd (fun x => ∑ l ∈ s, g l x)) ^ 2 =
        fun x => (∑ l ∈ s, A.dpart i wd (g l) x) ^ 2 := by
      rw [c1b_dpart_sum A i wd s hg]
      rfl
    rw [heq]
    exact integral_sq_sum_le A s fun l hl => c1b_dpart_continuous A i wd (hg l hl)
  rw [energy_eq' A m _ (smooth_sum A s hg),
    Finset.sum_congr rfl fun l hl => energy_eq' A m (g l) (hg l hl)]
  calc ∑ i, ∑ j ∈ Finset.range (m + 1), ∑ wd : Fin j → Fin d,
        A.integral ((A.dpart i wd (fun x => ∑ l ∈ s, g l x)) ^ 2)
      ≤ ∑ i, ∑ j ∈ Finset.range (m + 1), ∑ wd : Fin j → Fin d,
        ∑ l ∈ s, (s.card : ℝ) * A.integral ((A.dpart i wd (g l)) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun wd _ => ?_
        rw [← Finset.mul_sum]
        exact key i j wd
    _ = ∑ l ∈ s, ∑ i, ∑ j ∈ Finset.range (m + 1), ∑ wd : Fin j → Fin d,
        (s.card : ℝ) * A.integral ((A.dpart i wd (g l)) ^ 2) :=
        c1b_sum_swap A s m (fun l i j wd => (s.card : ℝ) * A.integral ((A.dpart i wd (g l)) ^ 2))
    _ = s.card * ∑ l ∈ s, ∑ i, ∑ j ∈ Finset.range (m + 1), ∑ wd : Fin j → Fin d,
        A.integral ((A.dpart i wd (g l)) ^ 2) := by
        simp only [Finset.mul_sum]

theorem energy_sub_le {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (m : ℕ) :
    A.energy m (fun x => f x - g x) ≤ 2 * A.energy m f + 2 * A.energy m g := by
  rw [energy_eq' A m _ (smooth_sub A hf hg), energy_eq' A m f hf, energy_eq' A m g hg,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun wd _ => ?_
  have heq : (A.dpart i wd (fun x => f x - g x)) ^ 2 =
      fun x => (A.dpart i wd f x - A.dpart i wd g x) ^ 2 := by
    funext x
    rw [Pi.pow_apply, c1b_dpart_sub A i wd hf hg]
  rw [heq]
  exact integral_sq_sub_le A (c1b_dpart_continuous A i wd hf) (c1b_dpart_continuous A i wd hg)

/-! ### The localized derivatives `dpart` -/

theorem dpart_zero_word (i : A.ι) (wd : Fin 0 → Fin d) (f : M → ℝ) :
    A.dpart i wd f = fun x => A.σ i x * f x := by
  funext x
  unfold Atlas.dpart
  rw [iteratedFDeriv_zero_apply]
  by_cases hx : x ∈ (A.ch i).source
  · simp [Atlas.hat, (A.ch i).left_inv hx]
  · simp [c1b_σ_eq_zero_of_notMem A hx]

theorem dpart_smooth (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) {f : M → ℝ} (hf : A.Smooth f) :
    A.Smooth (A.dpart i wd f) :=
  c1b_dpart_smooth A i wd hf

theorem dpart_continuous (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) {f : M → ℝ} (hf : A.Smooth f) :
    Continuous (A.dpart i wd f) :=
  c1b_dpart_continuous A i wd hf

theorem dpart_sum (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) {ι' : Type*} (s : Finset ι')
    {g : ι' → M → ℝ} (hg : ∀ l ∈ s, A.Smooth (g l)) :
    A.dpart i wd (fun x => ∑ l ∈ s, g l x) = fun x => ∑ l ∈ s, A.dpart i wd (g l) x :=
  c1b_dpart_sum A i wd s hg

theorem dpart_eq_zero_of_eventually (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) {g : M → ℝ} {x : M}
    (hg : g =ᶠ[𝓝 x] 0) : A.dpart i wd g x = 0 := by
  by_cases hx : x ∈ (A.ch i).source
  · have h := pd_eq_zero_of_eventually wd (hat_eventually_zero A hx hg)
    show A.σ i x * pd wd (A.hat i g) (A.ch i x) = 0
    rw [h, mul_zero]
  · simp [Atlas.dpart, c1b_σ_eq_zero_of_notMem A hx]

end Atlas

end CA
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
