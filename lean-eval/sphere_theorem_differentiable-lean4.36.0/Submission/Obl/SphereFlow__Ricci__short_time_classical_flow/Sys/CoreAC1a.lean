import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs

/-!
# Group C1a — basic facts on the atlas, cutoffs, extensions by zero,
the chain-rule bound between charts

Group C1a of the §4 toolkit (assembled in `Sys/CoreA.lean`); `d`-dimensional version of o071's
`An/CoreAC1a.lean` (same names and statements, with `Rn d` in place of `ℝ²`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}
namespace CA

/-! ### Euclidean cutoffs and extensions by zero (no atlas) -/

/-- A smooth cutoff equal to `1` on a neighbourhood of a compact set `K ⊆ U`. -/
theorem exists_cutoff {U K : Set (Rn d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : Rn d → ℝ, SC χ ∧ tsupport χ ⊆ U ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      ∃ V : Set (Rn d), IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, χ z = 1 := by
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨V, hVo, hKV, hVW, -⟩ := exists_open_between_and_isCompact_closure hK hWo hKW
  obtain ⟨f, hf, hfr, hfs, hf1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hWo isClosed_closure hVW
  have htsupp : tsupport f = closure W := by rw [tsupport, hfs]
  refine ⟨f, ⟨hf, ?_⟩, ?_, ?_, V, hVo, hKV, fun z hz => (hf1 z).1 (subset_closure hz)⟩
  · rw [HasCompactSupport, htsupp]; exact hWc
  · rw [htsupp]; exact hWU
  · intro z; exact hfr (mem_range_self z)

/-- A function smooth on an open set `W` and vanishing outside a compact `K ⊆ W` is `SC`. -/
theorem SC_of_contDiffOn {W : Set (Rn d)} (hW : IsOpen W) {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g W)
    {K : Set (Rn d)} (hK : IsCompact K) (hKW : K ⊆ W) (h0 : ∀ z, z ∉ K → g z = 0) : SC g := by
  refine ⟨?_, HasCompactSupport.intro hK h0⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ W
  · exact hg.contDiffAt (hW.mem_nhds hz)
  · have hzK : z ∈ Kᶜ := fun h => hz (hKW h)
    have : g =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
      exact h0 y hy
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- Uniform bounds of the derivatives of a smooth function on a compact subset of an open set. -/
theorem bound_on_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Rn d)}
    (hU : IsOpen U) {g : Rn d → E} (hg : ContDiffOn ℝ ∞ g U) {K : Set (Rn d)} (hK : IsCompact K)
    (hKU : K ⊆ U) (m : ℕ) : ∃ B : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ m g z‖ ≤ B := by
  have hc : ContinuousOn (iteratedFDerivWithin ℝ m g U) U :=
    hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine ⟨B, fun z hz => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen m hU (hKU hz)]
  exact hB z hz

section Atlas

set_option linter.unusedSectionVars false

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

/-! ### The partition functions -/

/-- Every point lies in the source of some chart. -/
private theorem c1a_exists_mem_source (x : M) : ∃ i, x ∈ (A.ch i).source := by
  by_contra h
  have h' : ∀ i, A.σ i x = 0 := fun i => by
    by_contra hi
    exact h ⟨i, A.σ_supp i (subset_tsupport _ hi)⟩
  have := A.σ_sum x
  simp [h'] at this

/-- A function whose chart representation is continuous on the target is continuous on the
source. -/
private theorem c1a_continuousOn_source {f : M → ℝ} (i : A.ι)
    (hf : ContinuousOn (f ∘ (A.ch i).symm) (A.ch i).target) :
    ContinuousOn f (A.ch i).source := by
  have h1 : ContinuousOn ((f ∘ (A.ch i).symm) ∘ (A.ch i)) (A.ch i).source :=
    hf.comp (A.ch i).continuousOn (A.ch i).mapsTo
  refine h1.congr ?_
  intro x hx
  simp [(A.ch i).left_inv hx]

/-- A function whose chart representations are all continuous is continuous. -/
private theorem c1a_continuous_of_hat {f : M → ℝ}
    (hf : ∀ i, ContinuousOn (f ∘ (A.ch i).symm) (A.ch i).target) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := c1a_exists_mem_source A x
  exact (c1a_continuousOn_source A i (hf i)).continuousAt ((A.ch i).open_source.mem_nhds hi)

theorem σ_continuous (i : A.ι) : Continuous (A.σ i) :=
  c1a_continuous_of_hat A (fun k => (A.σ_smooth k i).continuousOn)

theorem σ_sq_le_one (i : A.ι) (x : M) : A.σ i x ^ 2 ≤ 1 := by
  rw [← A.σ_sum x]
  exact Finset.single_le_sum (f := fun j => A.σ j x ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem σ_le_one (i : A.ι) (x : M) : A.σ i x ≤ 1 := by
  have h1 := σ_sq_le_one A i x
  have h2 := A.σ_nonneg i x
  nlinarith

theorem mem_source_of_σ_ne_zero {i : A.ι} {x : M} (h : A.σ i x ≠ 0) : x ∈ (A.ch i).source :=
  A.σ_supp i (subset_tsupport _ h)

theorem exists_σ_ne_zero (x : M) : ∃ i, A.σ i x ≠ 0 := by
  by_contra h
  have h' : ∀ i, A.σ i x = 0 := fun i => by
    by_contra hi
    exact h ⟨i, hi⟩
  have := A.σ_sum x
  simp [h'] at this

theorem isCompact_tsupport_σ (i : A.ι) : IsCompact (tsupport (A.σ i)) :=
  (isClosed_tsupport _).isCompact

theorem isCompact_image_chart (i : A.ι) {L : Set M} (hL : IsCompact L)
    (hLs : L ⊆ (A.ch i).source) : IsCompact ((A.ch i) '' L) :=
  hL.image_of_continuousOn ((A.ch i).continuousOn.mono hLs)

theorem image_chart_subset_target (i : A.ι) {L : Set M} (hLs : L ⊆ (A.ch i).source) :
    (A.ch i) '' L ⊆ (A.ch i).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (A.ch i).map_source (hLs hx)

theorem σ_hat_contDiffOn (i l : A.ι) : ContDiffOn ℝ ∞ (A.hat l (A.σ i)) (A.ch l).target :=
  A.σ_smooth l i

/-- `σ_i ∘ (ch l).symm` vanishes near every point of the target whose preimage is outside the
support of `σ_i`. -/
theorem σ_hat_eventually_zero {i l : A.ι} {y : Rn d} (hy : y ∈ (A.ch l).target)
    (hyi : (A.ch l).symm y ∉ tsupport (A.σ i)) : A.hat l (A.σ i) =ᶠ[𝓝 y] 0 := by
  have h1 : (tsupport (A.σ i))ᶜ ∈ 𝓝 ((A.ch l).symm y) :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hyi
  have h2 := (A.ch l).continuousAt_symm hy h1
  filter_upwards [h2] with z hz
  show A.σ i ((A.ch l).symm z) = 0
  exact image_eq_zero_of_notMem_tsupport hz

/-! ### Smooth functions on `M` -/

theorem smooth_continuous {f : M → ℝ} (hf : A.Smooth f) : Continuous f :=
  c1a_continuous_of_hat A (fun i => (hf i).continuousOn)

theorem hat_contDiffOn {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) :
    ContDiffOn ℝ ∞ (A.hat i f) (A.ch i).target := hf i

theorem smooth_add {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) :
    A.Smooth (fun x => f x + g x) := fun i => (hf i).add (hg i)

theorem smooth_sub {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) :
    A.Smooth (fun x => f x - g x) := fun i => (hf i).sub (hg i)

theorem smooth_mul {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) :
    A.Smooth (fun x => f x * g x) := fun i => (hf i).mul (hg i)

theorem smooth_sum {ι' : Type*} (s : Finset ι') {g : ι' → M → ℝ} (hg : ∀ l ∈ s, A.Smooth (g l)) :
    A.Smooth (fun x => ∑ l ∈ s, g l x) := fun i =>
  ContDiffOn.sum (f := fun l z => g l ((A.ch i).symm z)) (fun l hl => hg l hl i)

theorem smooth_σ (i : A.ι) : A.Smooth (A.σ i) := fun k => A.σ_smooth k i

/-! ### Charts, transition maps, extension by zero -/

theorem isOpen_dom (i l : A.ι) :
    IsOpen ((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source) :=
  (A.ch i).continuousOn_symm.isOpen_inter_preimage (A.ch i).open_target (A.ch l).open_source

theorem tr_contDiffOn (i l : A.ι) :
    ContDiffOn ℝ ∞ (A.tr i l) ((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source) :=
  A.trans_smooth i l

theorem tr_mapsTo (i l : A.ι) :
    MapsTo (A.tr i l) ((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source)
      ((A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch i).source) := by
  intro z hz
  refine ⟨(A.ch l).map_source hz.2, ?_⟩
  show (A.ch l).symm ((A.ch l) ((A.ch i).symm z)) ∈ (A.ch i).source
  rw [(A.ch l).left_inv hz.2]
  exact (A.ch i).map_target hz.1

theorem tr_tr {i l : A.ι} {z : Rn d}
    (hz : z ∈ (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source) : A.tr l i (A.tr i l z) = z := by
  show (A.ch i) ((A.ch l).symm ((A.ch l) ((A.ch i).symm z))) = z
  rw [(A.ch l).left_inv hz.2, (A.ch i).right_inv hz.1]

theorem tr_ch {i l : A.ι} {x : M} (hx : x ∈ (A.ch i).source) :
    A.tr i l (A.ch i x) = A.ch l x := by
  show (A.ch l) ((A.ch i).symm ((A.ch i) x)) = A.ch l x
  rw [(A.ch i).left_inv hx]

theorem hat_eq_comp_tr {i l : A.ι} (g : M → ℝ) {z : Rn d}
    (hz : z ∈ (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source) :
    A.hat i g =ᶠ[𝓝 z] (A.hat l g ∘ A.tr i l) := by
  filter_upwards [(isOpen_dom A i l).mem_nhds hz] with w hw
  show g ((A.ch i).symm w) = g ((A.ch l).symm ((A.ch l) ((A.ch i).symm w)))
  rw [(A.ch l).left_inv hw.2]

theorem hat_eventually_zero {i : A.ι} {g : M → ℝ} {x : M} (hx : x ∈ (A.ch i).source)
    (hg : g =ᶠ[𝓝 x] 0) : A.hat i g =ᶠ[𝓝 (A.ch i x)] 0 := by
  have hc : ContinuousAt (A.ch i).symm (A.ch i x) :=
    (A.ch i).continuousAt_symm ((A.ch i).map_source hx)
  have ht : Tendsto (A.ch i).symm (𝓝 (A.ch i x)) (𝓝 x) := by
    have := hc.tendsto
    rwa [(A.ch i).left_inv hx] at this
  exact ht.eventually hg

theorem ext0_eventuallyEq (i : A.ι) (g : Rn d → ℝ) {z : Rn d} (hz : z ∈ (A.ch i).target) :
    A.ext0 i g =ᶠ[𝓝 z] g := by
  filter_upwards [(A.ch i).open_target.mem_nhds hz] with y hy
  simp [Atlas.ext0, indicator_of_mem hy]

theorem ext0_SC (i : A.ι) {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g (A.ch i).target) {K : Set (Rn d)}
    (hK : IsCompact K) (hKt : K ⊆ (A.ch i).target)
    (h0 : ∀ z ∈ (A.ch i).target, z ∉ K → g z = 0) : SC (A.ext0 i g) := by
  refine SC_of_contDiffOn (A.ch i).open_target ?_ hK hKt ?_
  · exact hg.congr (fun z hz => by simp [Atlas.ext0, indicator_of_mem hz])
  · intro z hz
    by_cases h : z ∈ (A.ch i).target
    · simp [Atlas.ext0, indicator_of_mem h, h0 z h hz]
    · simp [Atlas.ext0, indicator_of_notMem h]

theorem SC_ext0_cutoff (i : A.ι) {χ : Rn d → ℝ} (hχ : SC χ) (hχt : tsupport χ ⊆ (A.ch i).target)
    {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g (A.ch i).target) :
    SC (A.ext0 i (fun z => χ z * g z)) := by
  refine ext0_SC A i (hχ.1.contDiffOn.mul hg) hχ.2 hχt ?_
  intro z _ hz
  rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- A function on `M` vanishing outside a compact subset of the source of chart `l`, whose
extended chart representation is smooth, is smooth. -/
theorem smooth_of_ext0 (l : A.ι) {L : Set M} (hL : IsCompact L) (hLs : L ⊆ (A.ch l).source)
    {g : M → ℝ} (h0 : ∀ x ∉ L, g x = 0) (hg : ContDiff ℝ ∞ (A.ext0 l (A.hat l g))) :
    A.Smooth g := by
  intro k
  rw [(A.ch k).open_target.contDiffOn_iff]
  intro z hz
  change ContDiffAt ℝ ∞ (A.hat k g) z
  by_cases hzL : (A.ch k).symm z ∈ L
  · have hzd : z ∈ (A.ch k).target ∩ (A.ch k).symm ⁻¹' (A.ch l).source := ⟨hz, hLs hzL⟩
    have h1 : A.hat k g =ᶠ[𝓝 z] (A.ext0 l (A.hat l g) ∘ A.tr k l) := by
      filter_upwards [hat_eq_comp_tr A g hzd, (isOpen_dom A k l).mem_nhds hzd] with w hw hwd
      rw [hw]
      show A.hat l g (A.tr k l w) = A.ext0 l (A.hat l g) (A.tr k l w)
      rw [Atlas.ext0, indicator_of_mem ((tr_mapsTo A k l hwd).1)]
    have h2 : ContDiffAt ℝ ∞ (A.tr k l) z :=
      (tr_contDiffOn A k l).contDiffAt ((isOpen_dom A k l).mem_nhds hzd)
    exact (hg.contDiffAt.comp z h2).congr_of_eventuallyEq h1
  · have h1 : A.hat k g =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      have hc : ContinuousAt (A.ch k).symm z := (A.ch k).continuousAt_symm hz
      filter_upwards [hc (hL.isClosed.isOpen_compl.mem_nhds hzL)] with w hw
      exact h0 _ hw
    exact contDiffAt_const.congr_of_eventuallyEq h1

theorem SC_ext0_hat (l : A.ι) {L : Set M} (hL : IsCompact L) (hLs : L ⊆ (A.ch l).source)
    {g : M → ℝ} (h0 : ∀ x ∉ L, g x = 0) (hg : ContDiff ℝ ∞ (A.ext0 l (A.hat l g))) :
    SC (A.ext0 l (A.hat l g)) := by
  refine ⟨hg, HasCompactSupport.intro (isCompact_image_chart A l hL hLs) ?_⟩
  intro z hz
  by_cases h : z ∈ (A.ch l).target
  · rw [Atlas.ext0, indicator_of_mem h]
    show g ((A.ch l).symm z) = 0
    apply h0
    intro hzL
    exact hz ⟨_, hzL, (A.ch l).right_inv h⟩
  · rw [Atlas.ext0, indicator_of_notMem h]

/-! ### Chain-rule bound between charts -/

theorem chain_bound (i l : A.ι) {L : Set M} (hL : IsCompact L)
    (hLs : L ⊆ (A.ch i).source ∩ (A.ch l).source) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : M → ℝ, ContDiffOn ℝ ∞ (A.hat l g) (A.ch l).target → ∀ x ∈ L,
      ‖iteratedFDeriv ℝ m (A.hat i g) (A.ch i x)‖ ≤
        C * ∑ r ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ r (A.hat l g) (A.ch l x)‖ := by
  have hSo : IsOpen ((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source) := isOpen_dom A i l
  have hKS : (A.ch i) '' L ⊆ (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(A.ch i).map_source (hLs hx).1, ?_⟩
    show (A.ch i).symm ((A.ch i) x) ∈ (A.ch l).source
    rw [(A.ch i).left_inv (hLs hx).1]
    exact (hLs hx).2
  have hK : IsCompact ((A.ch i) '' L) := isCompact_image_chart A i hL (fun x hx => (hLs hx).1)
  have hB : ∀ r : ℕ, ∃ B : ℝ, ∀ z ∈ (A.ch i) '' L, ‖iteratedFDeriv ℝ r (A.tr i l) z‖ ≤ B :=
    fun r => bound_on_compact hSo (tr_contDiffOn A i l) hK hKS r
  choose B hB using hB
  set D : ℝ := 1 + ∑ r ∈ Finset.range (m + 1), |B r| with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ r ∈ Finset.range (m + 1), |B r| := Finset.sum_nonneg (fun r _ => abs_nonneg _)
    linarith
  have hBD : ∀ r, r ≤ m → B r ≤ D := by
    intro r hr
    have h1 : |B r| ≤ ∑ r ∈ Finset.range (m + 1), |B r| :=
      Finset.single_le_sum (f := fun r => |B r|) (fun r _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hr))
    have h2 := le_abs_self (B r)
    linarith
  refine ⟨(m.factorial : ℝ) * D ^ m, by positivity, ?_⟩
  intro g hg x hx
  have hxS : A.ch i x ∈ (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source := hKS ⟨x, hx, rfl⟩
  have h1 : iteratedFDeriv ℝ m (A.hat i g) (A.ch i x) =
      iteratedFDerivWithin ℝ m (A.hat l g ∘ A.tr i l)
        ((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source) (A.ch i x) := by
    rw [iteratedFDerivWithin_of_isOpen m hSo hxS]
    exact ((hat_eq_comp_tr A g hxS).iteratedFDeriv ℝ m).eq_of_nhds
  rw [h1]
  have key := norm_iteratedFDerivWithin_comp_le (n := m) hg (tr_contDiffOn A i l)
    (by exact_mod_cast le_top) (A.ch l).open_target.uniqueDiffOn hSo.uniqueDiffOn
    (fun z hz => (tr_mapsTo A i l hz).1) hxS
    (C := ∑ r ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ r (A.hat l g) (A.ch l x)‖) (D := D) ?_ ?_
  · calc _ ≤ _ := key
      _ = _ := by ring
  · intro r hr
    rw [tr_ch A (hLs hx).1,
      iteratedFDerivWithin_of_isOpen r (A.ch l).open_target ((A.ch l).map_source (hLs hx).2)]
    exact Finset.single_le_sum (f := fun r => ‖iteratedFDeriv ℝ r (A.hat l g) (A.ch l x)‖)
      (fun r _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hr))
  · intro r hr1 hrm
    rw [iteratedFDerivWithin_of_isOpen r hSo hxS]
    calc ‖iteratedFDeriv ℝ r (A.tr i l) (A.ch i x)‖ ≤ B r := hB r _ ⟨x, hx, rfl⟩
      _ ≤ D := hBD r hrm
      _ ≤ D ^ r := le_self_pow₀ hD1 (by omega)

end Atlas

end CA
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
