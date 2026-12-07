
import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section Transition
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.transition, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:35-37, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- The transition `e⁻¹ ∘ h` between two charts, meaningful on `h ⁻¹' range e`. -/
def transition (h : ℝ → X) {e : ℝ → X} (he : IsOpenEmbedding e) : ℝ → ℝ :=
  fun s => (he.toOpenPartialHomeomorph e).symm (h s)

end Transition
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section Transition
variable {X : Type*} [TopologicalSpace X]
variable {h e : ℝ → X} (hh : IsOpenEmbedding h) (he : IsOpenEmbedding e)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.apply_transition, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:42-45, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include he in
theorem apply_transition {s : ℝ} (hs : s ∈ h ⁻¹' range e) :
    e (transition h he s) = h s := by
  have := (he.toOpenPartialHomeomorph e).right_inv (x := h s) (by simpa using hs)
  simpa [transition] using this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.continuousOn_transition, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:48-52, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include hh he in
theorem continuousOn_transition : ContinuousOn (transition h he) (h ⁻¹' range e) := by
  have hc := (he.toOpenPartialHomeomorph e).continuousOn_symm
  refine hc.comp hh.continuous.continuousOn ?_
  intro s hs
  simpa using hs

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.injOn_transition, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:55-58, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include hh he in
theorem injOn_transition : InjOn (transition h he) (h ⁻¹' range e) := by
  intro s hs t ht hst
  apply hh.injective
  rw [← apply_transition he hs, ← apply_transition he ht, hst]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.transition_eq_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:61-68, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include he in
theorem transition_eq_iff {s t : ℝ} : h s = e t ↔ s ∈ h ⁻¹' range e ∧ transition h he s = t := by
  constructor
  · intro hst
    have hs : s ∈ h ⁻¹' range e := ⟨t, hst.symm⟩
    refine ⟨hs, he.injective ?_⟩
    rw [apply_transition he hs, hst]
  · rintro ⟨hs, rfl⟩
    exact (apply_transition he hs).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.transition_closed, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:71-81, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include hh he in
/-- **Closed graph**: limits of transition pairs are transition pairs. -/
theorem transition_closed [T2Space X] {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℝ}
    {s t : ℝ} (hu : Tendsto u l (𝓝 s)) (hW : ∀ᶠ i in l, u i ∈ h ⁻¹' range e)
    (hφ : Tendsto (fun i => transition h he (u i)) l (𝓝 t)) : h s = e t := by
  have h1 : Tendsto (fun i => h (u i)) l (𝓝 (h s)) := (hh.continuous.tendsto s).comp hu
  have h2 : Tendsto (fun i => e (transition h he (u i))) l (𝓝 (e t)) :=
    (he.continuous.tendsto t).comp hφ
  have h3 : (fun i => e (transition h he (u i))) =ᶠ[l] fun i => h (u i) := by
    filter_upwards [hW] with i hi
    exact apply_transition he hi
  exact tendsto_nhds_unique h1 (h2.congr' h3)

end Transition
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section Ends
variable {X : Type*} [TopologicalSpace X] [T2Space X] {h e : ℝ → X} (hh : IsOpenEmbedding h) (he : IsOpenEmbedding e)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.transition_unbounded_right, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:91-115, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include hh he in
/-- Near a finite end `b` of an interval of the overlap, the transition is unbounded. -/
theorem transition_unbounded_right {s₀ b : ℝ} (hsb : s₀ < b)
    (hI : Ico s₀ b ⊆ h ⁻¹' range e) (hb : b ∉ h ⁻¹' range e) (M : ℝ) :
    ∃ s ∈ Ico s₀ b, M < |transition h he s| := by
  by_contra hcon
  push Not at hcon
  let u : ℕ → ℝ := fun n => b - (b - s₀) / (n + 2)
  have hpos : 0 < b - s₀ := sub_pos.mpr hsb
  have hu : ∀ n, u n ∈ Ico s₀ b := by
    intro n
    have hn : (0 : ℝ) < n + 2 := by positivity
    have h1 : (b - s₀) / (n + 2) ≤ b - s₀ := div_le_self hpos.le (by linarith)
    have h2 : 0 < (b - s₀) / (n + 2) := div_pos hpos hn
    constructor <;> simp only [u] <;> linarith
  have hlim : Tendsto u atTop (𝓝 b) := by
    have : Tendsto (fun n : ℕ => (b - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [u] using (tendsto_const_nhds (x := b)).sub this
  have hbd : ∀ n, transition h he (u n) ∈ Icc (-M) M := fun n =>
    abs_le.mp (hcon (u n) (hu n))
  obtain ⟨t, -, ψ, hψ, hψt⟩ := (isCompact_Icc (a := -M) (b := M)).tendsto_subseq hbd
  have hb' := transition_closed hh he (hlim.comp hψ.tendsto_atTop)
    (Eventually.of_forall fun n => hI (hu (ψ n))) hψt
  exact hb ⟨t, hb'.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.transition_unbounded_left, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:118-142, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include hh he in
/-- Near a finite end `a` of an interval of the overlap, the transition is unbounded. -/
theorem transition_unbounded_left {a s₀ : ℝ} (has : a < s₀)
    (hI : Ioc a s₀ ⊆ h ⁻¹' range e) (ha : a ∉ h ⁻¹' range e) (M : ℝ) :
    ∃ s ∈ Ioc a s₀, M < |transition h he s| := by
  by_contra hcon
  push Not at hcon
  let u : ℕ → ℝ := fun n => a + (s₀ - a) / (n + 2)
  have hpos : 0 < s₀ - a := sub_pos.mpr has
  have hu : ∀ n, u n ∈ Ioc a s₀ := by
    intro n
    have hn : (0 : ℝ) < n + 2 := by positivity
    have h1 : (s₀ - a) / (n + 2) ≤ s₀ - a := div_le_self hpos.le (by linarith)
    have h2 : 0 < (s₀ - a) / (n + 2) := div_pos hpos hn
    constructor <;> simp only [u] <;> linarith
  have hlim : Tendsto u atTop (𝓝 a) := by
    have : Tendsto (fun n : ℕ => (s₀ - a) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [u] using (tendsto_const_nhds (x := a)).add this
  have hbd : ∀ n, transition h he (u n) ∈ Icc (-M) M := fun n =>
    abs_le.mp (hcon (u n) (hu n))
  obtain ⟨t, -, ψ, hψ, hψt⟩ := (isCompact_Icc (a := -M) (b := M)).tendsto_subseq hbd
  have ha' := transition_closed hh he (hlim.comp hψ.tendsto_atTop)
    (Eventually.of_forall fun n => hI (hu (ψ n))) hψt
  exact ha ⟨t, ha'.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.range_subset_of_unbounded, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:146-158, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
omit [T2Space X] in
include hh he in
/-- If the transition is unbounded above and below on an interval of the overlap, the range of
`e` lies in the range of `h`. -/
theorem range_subset_of_unbounded {a b : ℝ} (hI : Ioo a b ⊆ h ⁻¹' range e)
    (hup : ∀ M, ∃ s ∈ Ioo a b, M < transition h he s)
    (hdown : ∀ M, ∃ s ∈ Ioo a b, transition h he s < M) : range e ⊆ range h := by
  have hpc : IsPreconnected (transition h he '' Ioo a b) :=
    isPreconnected_Ioo.image _ ((continuousOn_transition hh he).mono hI)
  rintro _ ⟨t, rfl⟩
  obtain ⟨s₁, hs₁, h₁⟩ := hdown t
  obtain ⟨s₂, hs₂, h₂⟩ := hup t
  obtain ⟨s, hs, hst⟩ := hpc.Icc_subset (mem_image_of_mem _ hs₁) (mem_image_of_mem _ hs₂)
    ⟨h₁.le, h₂.le⟩
  exact ⟨s, by rw [← hst]; exact (apply_transition he (hI hs)).symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.overlap_ray, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:161-248, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include hh he in
/-- **No bounded components**: if `range e ⊄ range h`, every point of the overlap
`h ⁻¹' range e` lies on a ray contained in the overlap. -/
theorem overlap_ray (hne : ¬ range e ⊆ range h) {s₀ : ℝ} (hs₀ : s₀ ∈ h ⁻¹' range e) :
    Ici s₀ ⊆ h ⁻¹' range e ∨ Iic s₀ ⊆ h ⁻¹' range e := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hR, hL⟩ := hcon
  have hWo : IsOpen (h ⁻¹' range e) := he.isOpen_range.preimage hh.continuous
  -- the first exit to the right
  obtain ⟨b₁, hb₁, hb₁W⟩ := not_subset.mp hR
  have hRne : (Ici s₀ ∩ (h ⁻¹' range e)ᶜ).Nonempty := ⟨b₁, hb₁, hb₁W⟩
  have hRbdd : BddBelow (Ici s₀ ∩ (h ⁻¹' range e)ᶜ) := ⟨s₀, fun x hx => hx.1⟩
  set b := sInf (Ici s₀ ∩ (h ⁻¹' range e)ᶜ) with hb_def
  have hbmem : b ∈ Ici s₀ ∩ (h ⁻¹' range e)ᶜ :=
    (isClosed_Ici.inter hWo.isClosed_compl).csInf_mem hRne hRbdd
  have hsb : s₀ < b := lt_of_le_of_ne hbmem.1 fun heq => hbmem.2 (heq ▸ hs₀)
  have hIco : Ico s₀ b ⊆ h ⁻¹' range e := by
    intro s hs
    by_contra hsW
    have : b ≤ s := csInf_le hRbdd ⟨hs.1, hsW⟩
    linarith [hs.2]
  -- the first exit to the left
  obtain ⟨a₁, ha₁, ha₁W⟩ := not_subset.mp hL
  have hLne : (Iic s₀ ∩ (h ⁻¹' range e)ᶜ).Nonempty := ⟨a₁, ha₁, ha₁W⟩
  have hLbdd : BddAbove (Iic s₀ ∩ (h ⁻¹' range e)ᶜ) := ⟨s₀, fun x hx => hx.1⟩
  set a := sSup (Iic s₀ ∩ (h ⁻¹' range e)ᶜ) with ha_def
  have hamem : a ∈ Iic s₀ ∩ (h ⁻¹' range e)ᶜ :=
    (isClosed_Iic.inter hWo.isClosed_compl).csSup_mem hLne hLbdd
  have has : a < s₀ := lt_of_le_of_ne hamem.1 fun heq => hamem.2 (heq ▸ hs₀)
  have hIoc : Ioc a s₀ ⊆ h ⁻¹' range e := by
    intro s hs
    by_contra hsW
    have : s ≤ a := le_csSup hLbdd ⟨hs.2, hsW⟩
    linarith [hs.1]
  have hIoo : Ioo a b ⊆ h ⁻¹' range e := by
    intro s hs
    rcases le_or_gt s s₀ with hle | hgt
    · exact hIoc ⟨hs.1, hle⟩
    · exact hIco ⟨hgt.le, hs.2⟩
  have hab : a < b := has.trans hsb
  have hs₀I : s₀ ∈ Ioo a b := ⟨has, hsb⟩
  set φ := transition h he
  rcases ((continuousOn_transition hh he).mono hIoo).strictMonoOn_of_injOn_Ioo hab
      ((injOn_transition hh he).mono hIoo) with hmono | hanti
  · apply hne
    refine range_subset_of_unbounded hh he hIoo (fun M => ?_) (fun M => ?_)
    · obtain ⟨s, hs, hM⟩ := transition_unbounded_right hh he hsb hIco hbmem.2 (max M |φ s₀|)
      have hsI : s ∈ Ioo a b := ⟨has.trans_le hs.1, hs.2⟩
      have hge : φ s₀ ≤ φ s := hmono.monotoneOn hs₀I hsI hs.1
      refine ⟨s, hsI, ?_⟩
      rcases le_or_gt 0 (φ s) with h0 | h0
      · rw [abs_of_nonneg h0] at hM
        exact (le_max_left _ _).trans_lt hM
      · have := neg_abs_le (φ s₀)
        rw [abs_of_neg h0] at hM
        linarith [le_max_right M |φ s₀|]
    · obtain ⟨s, hs, hM⟩ := transition_unbounded_left hh he has hIoc hamem.2 (max (-M) |φ s₀|)
      have hsI : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_lt hsb⟩
      have hle : φ s ≤ φ s₀ := hmono.monotoneOn hsI hs₀I hs.2
      refine ⟨s, hsI, ?_⟩
      rcases le_or_gt 0 (φ s) with h0 | h0
      · have := le_abs_self (φ s₀)
        rw [abs_of_nonneg h0] at hM
        linarith [le_max_right (-M) |φ s₀|]
      · rw [abs_of_neg h0] at hM
        linarith [le_max_left (-M) |φ s₀|]
  · apply hne
    refine range_subset_of_unbounded hh he hIoo (fun M => ?_) (fun M => ?_)
    · obtain ⟨s, hs, hM⟩ := transition_unbounded_left hh he has hIoc hamem.2 (max M |φ s₀|)
      have hsI : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_lt hsb⟩
      have hge : φ s₀ ≤ φ s := hanti.antitoneOn hsI hs₀I hs.2
      refine ⟨s, hsI, ?_⟩
      rcases le_or_gt 0 (φ s) with h0 | h0
      · rw [abs_of_nonneg h0] at hM
        exact (le_max_left _ _).trans_lt hM
      · have := neg_abs_le (φ s₀)
        rw [abs_of_neg h0] at hM
        linarith [le_max_right M |φ s₀|]
    · obtain ⟨s, hs, hM⟩ := transition_unbounded_right hh he hsb hIco hbmem.2 (max (-M) |φ s₀|)
      have hsI : s ∈ Ioo a b := ⟨has.trans_le hs.1, hs.2⟩
      have hle : φ s ≤ φ s₀ := hanti.antitoneOn hs₀I hsI hs.1
      refine ⟨s, hsI, ?_⟩
      rcases le_or_gt 0 (φ s) with h0 | h0
      · have := le_abs_self (φ s₀)
        rw [abs_of_nonneg h0] at hM
        linarith [le_max_right (-M) |φ s₀|]
      · rw [abs_of_neg h0] at hM
        linarith [le_max_left (-M) |φ s₀|]

end Ends
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section Glue

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.strictMonoOn_or_strictAntiOn_Ioi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:254-260, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- Continuous injective maps on a ray are strictly monotone or antitone. -/
theorem strictMonoOn_or_strictAntiOn_Ioi {a : ℝ} {f : ℝ → ℝ} (hf_c : ContinuousOn f (Ioi a))
    (hf_i : InjOn f (Ioi a)) : StrictMonoOn f (Ioi a) ∨ StrictAntiOn f (Ioi a) := by
  have : Inhabited (Ioi a) := ⟨⟨a + 1, by simp⟩⟩
  have : StrictMono ((Ioi a).domRestrict f) ∨ StrictAnti ((Ioi a).domRestrict f) :=
    Continuous.strictMono_of_inj hf_c.domRestrict hf_i.injective
  exact this.imp strictMono_domRestrict.mp strictAntiOn_iff_strictAnti.mpr

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.isOpen_image_of_strictMonoOn, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:262-282, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- A continuous strictly increasing map on an open set `U ⊆ ℝ` maps open subsets of `U` to
open sets. -/
theorem isOpen_image_of_strictMonoOn {U V : Set ℝ} {ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ U) (hm : StrictMonoOn ψ U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsOpen (ψ '' V) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV s hs
  have hsub : Icc (s - ε / 2) (s + ε / 2) ⊆ V := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hlo : s - ε / 2 ∈ V := hsub ⟨le_rfl, by linarith⟩
  have hhi : s + ε / 2 ∈ V := hsub ⟨by linarith, le_rfl⟩
  refine ⟨Ioo (ψ (s - ε / 2)) (ψ (s + ε / 2)), ?_, isOpen_Ioo, ?_⟩
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by linarith) (hc.mono (hsub.trans hVU))
      (Ioo_subset_Icc_self ht)
    exact ⟨x, hsub hx, rfl⟩
  · exact ⟨hm (hVU hlo) (hVU hs) (by linarith), hm (hVU hs) (hVU hhi) (by linarith)⟩

end Glue
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section Glue
variable {X : Type*} [TopologicalSpace X] [T2Space X] {h e : ℝ → X} (hh : IsOpenEmbedding h) (he : IsOpenEmbedding e)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.glue_Ioi_mono, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:288-416, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include hh he in
/-- **Gluing along one end** (increasing case): if the overlap is the ray `Ioi a` and the
transition is increasing there, `h` and `e` glue to one chart whose range is the union. -/
theorem glue_Ioi_mono {a : ℝ} (hW : h ⁻¹' range e = Ioi a)
    (hmono : StrictMonoOn (transition h he) (Ioi a)) :
    ∃ h' : ℝ → X, IsOpenEmbedding h' ∧ range h' = range h ∪ range e := by
  classical
  set φ := transition h he with hφ_def
  have hWa : ∀ s, s ∈ h ⁻¹' range e ↔ a < s := fun s => by rw [hW]; rfl
  set s₁ := a + 1 with hs₁
  set t₁ := φ s₁ with ht₁
  have has₁ : a < s₁ := by linarith
  -- `φ` is unbounded below near `a`
  have hdown : ∀ t, t ≤ t₁ → ∃ s ∈ Ioc a s₁, φ s = t := by
    intro t ht
    obtain ⟨s, hs, hM⟩ := transition_unbounded_left hh he has₁
      (fun x hx => (hWa x).mpr hx.1) (fun h' => lt_irrefl a ((hWa a).mp h')) (max (-t) |t₁|)
    have hle : φ s ≤ t₁ := hmono.monotoneOn hs.1 has₁ hs.2
    have hst : φ s ≤ t := by
      rcases le_or_gt 0 (φ s) with h0 | h0
      · have := le_abs_self t₁
        rw [abs_of_nonneg h0] at hM
        linarith [le_max_right (-t) |t₁|]
      · rw [abs_of_neg h0] at hM
        linarith [le_max_left (-t) |t₁|]
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hs.2
      ((continuousOn_transition hh he).mono fun y hy => (hWa y).mpr (hs.1.trans_le hy.1))
      ⟨hst, ht⟩
    exact ⟨x, ⟨hs.1.trans_le hx.1, hx.2⟩, hxt⟩
  let ψ : ℝ → ℝ := fun s => if s ≤ s₁ then φ s else t₁ + (s - s₁)
  let h' : ℝ → X := fun s => if s ≤ s₁ then h s else e (t₁ + (s - s₁))
  have hjoin : h s₁ = e t₁ := (apply_transition he ((hWa s₁).mpr has₁)).symm
  -- on `Ioi a`, `h' = e ∘ ψ`
  have hh'ψ : ∀ s, a < s → h' s = e (ψ s) := by
    intro s hs
    simp only [h', ψ]
    split_ifs
    · exact (apply_transition he ((hWa s).mpr hs)).symm
    · rfl
  have hψc : ContinuousOn ψ (Ioi a) := by
    have h1 : ContinuousOn φ (Ioi a) := by
      have := continuousOn_transition hh he
      rwa [hW] at this
    refine ContinuousOn.if (fun s hs => ?_) (h1.mono fun x hx => hx.1) ?_
    · have hfr : s = s₁ := by
        have := hs.2
        rw [show {x : ℝ | x ≤ s₁} = Iic s₁ from rfl, frontier_Iic] at this
        exact this
      simp [hfr, t₁]
    · exact (continuous_const.add (continuous_id.sub continuous_const)).continuousOn
  have hψm : StrictMonoOn ψ (Ioi a) := by
    intro x hx y hy hxy
    simp only [ψ]
    split_ifs with h1 h2 h2
    · exact hmono hx hy hxy
    · have : φ x ≤ t₁ := hmono.monotoneOn hx has₁ h1
      linarith
    · exact absurd (hxy.le.trans h2) h1
    · linarith
  have hh'c : Continuous h' := by
    refine Continuous.if_le hh.continuous (he.continuous.comp
      (continuous_const.add (continuous_id.sub continuous_const))) continuous_id
      continuous_const fun s hs => ?_
    rw [hs, sub_self, add_zero]
    exact hjoin
  have hh'inj : Injective h' := by
    intro x y hxy
    simp only [h'] at hxy
    split_ifs at hxy with hx hy hy
    · exact hh.injective hxy
    · exfalso
      obtain ⟨hxW, hφx⟩ := (transition_eq_iff he).mp hxy
      have hxa := (hWa x).mp hxW
      have : φ x ≤ t₁ := hmono.monotoneOn hxa has₁ hx
      linarith [lt_of_not_ge hy]
    · exfalso
      obtain ⟨hyW, hφy⟩ := (transition_eq_iff he).mp hxy.symm
      have hya := (hWa y).mp hyW
      have : φ y ≤ t₁ := hmono.monotoneOn hya has₁ hy
      linarith [lt_of_not_ge hx]
    · have := he.injective hxy
      linarith
  have hh'o : IsOpenMap h' := by
    intro V hV
    have hsplit : h' '' V = h '' (V ∩ Iio s₁) ∪ e '' (ψ '' (V ∩ Ioi a)) := by
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        rcases lt_or_ge s s₁ with hlt | hge
        · left
          refine ⟨s, ⟨hs, hlt⟩, ?_⟩
          simp [h', hlt.le]
        · right
          exact ⟨ψ s, ⟨s, ⟨hs, has₁.trans_le hge⟩, rfl⟩, (hh'ψ s (has₁.trans_le hge)).symm⟩
      · rintro (⟨s, ⟨hs, hlt⟩, rfl⟩ | ⟨_, ⟨s, ⟨hs, has⟩, rfl⟩, rfl⟩)
        · exact ⟨s, hs, by simp [h', (show s < s₁ from hlt).le]⟩
        · exact ⟨s, hs, hh'ψ s has⟩
    rw [hsplit]
    exact (hh.isOpenMap _ (hV.inter isOpen_Iio)).union (he.isOpenMap _
      (isOpen_image_of_strictMonoOn hψc hψm (hV.inter isOpen_Ioi)
        inter_subset_right))
  refine ⟨h', IsOpenEmbedding.of_continuous_injective_isOpenMap hh'c hh'inj hh'o, ?_⟩
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    simp only [h']
    split_ifs
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · rintro (⟨s, rfl⟩ | ⟨t, rfl⟩)
    · rcases le_or_gt s s₁ with hle | hgt
      · exact ⟨s, by simp [h', hle]⟩
      · have hsa : a < s := has₁.trans hgt
        have hφs : t₁ < φ s := hmono has₁ hsa hgt
        refine ⟨s₁ + (φ s - t₁), ?_⟩
        have hn : ¬ s₁ + (φ s - t₁) ≤ s₁ := by linarith
        simp only [h', hn, ite_false]
        rw [show t₁ + (s₁ + (φ s - t₁) - s₁) = φ s by ring]
        exact apply_transition he ((hWa s).mpr hsa)
    · rcases le_or_gt t₁ t with hle | hlt
      · rcases eq_or_lt_of_le hle with heq | hlt'
        · exact ⟨s₁, by simp [h', ← heq, hjoin]⟩
        · refine ⟨s₁ + (t - t₁), ?_⟩
          have hn : ¬ s₁ + (t - t₁) ≤ s₁ := by linarith
          simp only [h', hn, ite_false]
          rw [show t₁ + (s₁ + (t - t₁) - s₁) = t by ring]
      · obtain ⟨s, hs, rfl⟩ := hdown t hlt.le
        refine ⟨s, ?_⟩
        simp only [h', hs.2, ite_true]
        exact (apply_transition he ((hWa s).mpr hs.1)).symm

end Glue
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section Structure

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.eq_Ioi_of_isOpen_upperSet, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:422-447, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- An open upper set of `ℝ`, nonempty and not everything, is an open ray `Ioi a`. -/
theorem eq_Ioi_of_isOpen_upperSet {R : Set ℝ} (hR : IsOpen R)
    (hup : ∀ s ∈ R, ∀ s', s ≤ s' → s' ∈ R) (hne : R.Nonempty) (hnu : R ≠ univ) :
    ∃ a, R = Ioi a := by
  have hbdd : BddBelow R := by
    by_contra hb
    apply hnu
    rw [eq_univ_iff_forall]
    intro x
    rw [not_bddBelow_iff] at hb
    obtain ⟨r, hr, hrx⟩ := hb x
    exact hup r hr x hrx.le
  refine ⟨sInf R, ?_⟩
  ext s
  constructor
  · intro hs
    refine lt_of_le_of_ne (csInf_le hbdd hs) fun heq => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hR (sInf R) (heq ▸ hs)
    have hmem : sInf R - ε / 2 ∈ R := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have := csInf_le hbdd hmem
    linarith
  · intro hs
    obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt hne hs
    exact hup r hr s hrs.le

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.eq_Iio_of_isOpen_lowerSet, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:449-474, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- An open lower set of `ℝ`, nonempty and not everything, is an open ray `Iio b`. -/
theorem eq_Iio_of_isOpen_lowerSet {L : Set ℝ} (hL : IsOpen L)
    (hdown : ∀ s ∈ L, ∀ s', s' ≤ s → s' ∈ L) (hne : L.Nonempty) (hnu : L ≠ univ) :
    ∃ b, L = Iio b := by
  have hbdd : BddAbove L := by
    by_contra hb
    apply hnu
    rw [eq_univ_iff_forall]
    intro x
    rw [not_bddAbove_iff] at hb
    obtain ⟨r, hr, hrx⟩ := hb x
    exact hdown r hr x hrx.le
  refine ⟨sSup L, ?_⟩
  ext s
  constructor
  · intro hs
    refine lt_of_le_of_ne (le_csSup hbdd hs) fun heq => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hL (sSup L) (heq ▸ hs)
    have hmem : sSup L + ε / 2 ∈ L := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have := le_csSup hbdd hmem
    linarith
  · intro hs
    obtain ⟨r, hr, hrs⟩ := exists_lt_of_lt_csSup hne hs
    exact hdown r hr s hrs.le

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.shape_of_rays, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:476-544, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- **Shape of the overlap**: an open subset of `ℝ` other than `ℝ`, each point of which lies on
a ray inside it, is empty, one open ray, or two opposite open rays. -/
theorem shape_of_rays {W : Set ℝ} (hW : IsOpen W) (hnu : W ≠ univ)
    (hray : ∀ s ∈ W, Ici s ⊆ W ∨ Iic s ⊆ W) :
    W = ∅ ∨ (∃ a, W = Ioi a) ∨ (∃ b, W = Iio b) ∨ ∃ b a, b ≤ a ∧ W = Iio b ∪ Ioi a := by
  let R := {s | Ici s ⊆ W}
  let L := {s | Iic s ⊆ W}
  have hRW : R ⊆ W := fun s hs => hs (le_refl s)
  have hLW : L ⊆ W := fun s hs => hs (le_refl s)
  have hWRL : W = R ∪ L := by
    ext s
    exact ⟨fun hs => hray s hs, fun hs => hs.elim (fun h => hRW h) (fun h => hLW h)⟩
  have hRup : ∀ s ∈ R, ∀ s', s ≤ s' → s' ∈ R := fun s hs s' hss' =>
    (Ici_subset_Ici.mpr hss').trans hs
  have hLdown : ∀ s ∈ L, ∀ s', s' ≤ s → s' ∈ L := fun s hs s' hss' =>
    (Iic_subset_Iic.mpr hss').trans hs
  have hRo : IsOpen R := by
    rw [Metric.isOpen_iff]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW s (hRW hs)
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    intro y hy
    rcases le_or_gt s y with hsy | hsy
    · exact hs hsy
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.out]
  have hLo : IsOpen L := by
    rw [Metric.isOpen_iff]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW s (hLW hs)
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    intro y hy
    rcases le_or_gt y s with hsy | hsy
    · exact hs hsy
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.out]
  have hRnu : R ≠ univ := fun h => hnu (Set.eq_univ_of_subset (h ▸ hRW) rfl)
  have hLnu : L ≠ univ := fun h => hnu (Set.eq_univ_of_subset (h ▸ hLW) rfl)
  have hdisj : ∀ s, s ∈ R → s ∈ L → False := by
    intro s hR hL
    apply hnu
    rw [eq_univ_iff_forall]
    intro x
    rcases le_total s x with h | h
    · exact hR h
    · exact hL h
  rcases R.eq_empty_or_nonempty with hR0 | hRne <;>
    rcases L.eq_empty_or_nonempty with hL0 | hLne
  · left
    rw [hWRL, hR0, hL0, union_empty]
  · obtain ⟨b, hb⟩ := eq_Iio_of_isOpen_lowerSet hLo hLdown hLne hLnu
    right; right; left
    exact ⟨b, by rw [hWRL, hR0, empty_union, hb]⟩
  · obtain ⟨a, ha⟩ := eq_Ioi_of_isOpen_upperSet hRo hRup hRne hRnu
    right; left
    exact ⟨a, by rw [hWRL, hL0, union_empty, ha]⟩
  · obtain ⟨a, ha⟩ := eq_Ioi_of_isOpen_upperSet hRo hRup hRne hRnu
    obtain ⟨b, hb⟩ := eq_Iio_of_isOpen_lowerSet hLo hLdown hLne hLnu
    right; right; right
    refine ⟨b, a, ?_, by rw [hWRL, ha, hb, union_comm]⟩
    by_contra hab
    push Not at hab
    have hm : (a + b) / 2 ∈ R := by rw [ha]; show a < (a + b) / 2; linarith
    have hm' : (a + b) / 2 ∈ L := by rw [hb]; show (a + b) / 2 < b; linarith
    exact hdisj _ hm hm'

end Structure
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section EndRays

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.strictMonoOn_or_strictAntiOn_Iio, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:550-556, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- Continuous injective maps on a ray `Iio b` are strictly monotone or antitone. -/
theorem strictMonoOn_or_strictAntiOn_Iio {b : ℝ} {f : ℝ → ℝ} (hf_c : ContinuousOn f (Iio b))
    (hf_i : InjOn f (Iio b)) : StrictMonoOn f (Iio b) ∨ StrictAntiOn f (Iio b) := by
  have : Inhabited (Iio b) := ⟨⟨b - 1, by simp⟩⟩
  have : StrictMono ((Iio b).domRestrict f) ∨ StrictAnti ((Iio b).domRestrict f) :=
    Continuous.strictMono_of_inj hf_c.domRestrict hf_i.injective
  exact this.imp strictMono_domRestrict.mp strictAntiOn_iff_strictAnti.mpr

end EndRays
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section EndRays
variable {X : Type*} [TopologicalSpace X] [T2Space X] {h e : ℝ → X} (hh : IsOpenEmbedding h) (he : IsOpenEmbedding e)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.end_ray_right, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:562-605, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include hh he in
/-- Near the finite end `b` of an overlap ray `Iio b`, the transition sweeps out a whole ray
of parameters of `e`. -/
theorem end_ray_right {b : ℝ} (hIio : Iio b ⊆ h ⁻¹' range e) (hb : b ∉ h ⁻¹' range e) :
    ∃ c, (∀ t, c < t → ∃ s ∈ Ioo (b - 1) b, transition h he s = t) ∨
      (∀ t, t < c → ∃ s ∈ Ioo (b - 1) b, transition h he s = t) := by
  set φ := transition h he
  have hc : ContinuousOn φ (Iio b) := (continuousOn_transition hh he).mono hIio
  have hi : InjOn φ (Iio b) := (injOn_transition hh he).mono hIio
  have hb1 : b - 1 < b := by linarith
  have hIco : Ico (b - 1) b ⊆ h ⁻¹' range e := fun s hs => hIio hs.2
  refine ⟨φ (b - 1), ?_⟩
  rcases strictMonoOn_or_strictAntiOn_Iio hc hi with hmono | hanti
  · left
    intro t ht
    obtain ⟨s, hs, hM⟩ := transition_unbounded_right hh he hb1 hIco hb (max t |φ (b - 1)|)
    have hge : φ (b - 1) ≤ φ s := hmono.monotoneOn (show b - 1 < b by linarith) hs.2 hs.1
    have hts : t < φ s := by
      rcases le_or_gt 0 (φ s) with h0 | h0
      · rw [abs_of_nonneg h0] at hM
        exact (le_max_left _ _).trans_lt hM
      · have := neg_abs_le (φ (b - 1))
        rw [abs_of_neg h0] at hM
        linarith [le_max_right t |φ (b - 1)|]
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hs.1 (hc.mono fun y hy => hy.2.trans_lt hs.2)
      ⟨ht.le, hts.le⟩
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, hx.2.trans_lt hs.2⟩, hxt⟩
    rintro rfl
    exact absurd hxt (ne_of_lt ht)
  · right
    intro t ht
    obtain ⟨s, hs, hM⟩ := transition_unbounded_right hh he hb1 hIco hb (max (-t) |φ (b - 1)|)
    have hle : φ s ≤ φ (b - 1) := hanti.antitoneOn (show b - 1 < b by linarith) hs.2 hs.1
    have hts : φ s < t := by
      rcases le_or_gt 0 (φ s) with h0 | h0
      · have := le_abs_self (φ (b - 1))
        rw [abs_of_nonneg h0] at hM
        linarith [le_max_right (-t) |φ (b - 1)|]
      · rw [abs_of_neg h0] at hM
        linarith [le_max_left (-t) |φ (b - 1)|]
    have hcont : ContinuousOn φ (Icc (b - 1) s) := hc.mono fun y hy => hy.2.trans_lt hs.2
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc' hs.1 hcont ⟨hts.le, ht.le⟩
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, hx.2.trans_lt hs.2⟩, hxt⟩
    rintro rfl
    exact absurd hxt (ne_of_gt ht)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.end_ray_left, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:608-651, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include hh he in
/-- Near the finite end `a` of an overlap ray `Ioi a`, the transition sweeps out a whole ray
of parameters of `e`. -/
theorem end_ray_left {a : ℝ} (hIoi : Ioi a ⊆ h ⁻¹' range e) (ha : a ∉ h ⁻¹' range e) :
    ∃ c, (∀ t, c < t → ∃ s ∈ Ioo a (a + 1), transition h he s = t) ∨
      (∀ t, t < c → ∃ s ∈ Ioo a (a + 1), transition h he s = t) := by
  set φ := transition h he
  have hc : ContinuousOn φ (Ioi a) := (continuousOn_transition hh he).mono hIoi
  have hi : InjOn φ (Ioi a) := (injOn_transition hh he).mono hIoi
  have ha1 : a < a + 1 := by linarith
  have hIoc : Ioc a (a + 1) ⊆ h ⁻¹' range e := fun s hs => hIoi hs.1
  refine ⟨φ (a + 1), ?_⟩
  rcases strictMonoOn_or_strictAntiOn_Ioi hc hi with hmono | hanti
  · right
    intro t ht
    obtain ⟨s, hs, hM⟩ := transition_unbounded_left hh he ha1 hIoc ha (max (-t) |φ (a + 1)|)
    have hle : φ s ≤ φ (a + 1) := hmono.monotoneOn hs.1 (show a < a + 1 by linarith) hs.2
    have hts : φ s < t := by
      rcases le_or_gt 0 (φ s) with h0 | h0
      · have := le_abs_self (φ (a + 1))
        rw [abs_of_nonneg h0] at hM
        linarith [le_max_right (-t) |φ (a + 1)|]
      · rw [abs_of_neg h0] at hM
        linarith [le_max_left (-t) |φ (a + 1)|]
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hs.2 (hc.mono fun y hy => hs.1.trans_le hy.1)
      ⟨hts.le, ht.le⟩
    refine ⟨x, ⟨hs.1.trans_le hx.1, lt_of_le_of_ne hx.2 ?_⟩, hxt⟩
    rintro rfl
    exact absurd hxt (ne_of_gt ht)
  · left
    intro t ht
    obtain ⟨s, hs, hM⟩ := transition_unbounded_left hh he ha1 hIoc ha (max t |φ (a + 1)|)
    have hge : φ (a + 1) ≤ φ s := hanti.antitoneOn hs.1 (show a < a + 1 by linarith) hs.2
    have hts : t < φ s := by
      rcases le_or_gt 0 (φ s) with h0 | h0
      · rw [abs_of_nonneg h0] at hM
        exact (le_max_left _ _).trans_lt hM
      · have := neg_abs_le (φ (a + 1))
        rw [abs_of_neg h0] at hM
        linarith [le_max_right t |φ (a + 1)|]
    have hcont : ContinuousOn φ (Icc s (a + 1)) := hc.mono fun y hy => hs.1.trans_le hy.1
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc' hs.2 hcont ⟨ht.le, hts.le⟩
    refine ⟨x, ⟨hs.1.trans_le hx.1, lt_of_le_of_ne hx.2 ?_⟩, hxt⟩
    rintro rfl
    exact absurd hxt (ne_of_lt ht)

end EndRays
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section TwoRays
variable {X : Type*} [TopologicalSpace X] [T2Space X] {h e : ℝ → X} (hh : IsOpenEmbedding h) (he : IsOpenEmbedding e)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.isCompact_union_of_two_rays, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:661-747, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
include hh he in
/-- **Two rays close up**: if the overlap of `h` with `e` consists of two opposite rays, the
union of the two ranges is compact. -/
theorem isCompact_union_of_two_rays {a b : ℝ} (hab : b ≤ a)
    (hW : h ⁻¹' range e = Iio b ∪ Ioi a) : IsCompact (range h ∪ range e) := by
  set φ := transition h he
  have hIio : Iio b ⊆ h ⁻¹' range e := by rw [hW]; exact subset_union_left
  have hIoi : Ioi a ⊆ h ⁻¹' range e := by rw [hW]; exact subset_union_right
  have hb : b ∉ h ⁻¹' range e := by
    rw [hW]
    rintro (hb | hb)
    · exact lt_irrefl b hb
    · exact absurd (lt_of_le_of_lt hab hb) (lt_irrefl b)
  have ha : a ∉ h ⁻¹' range e := by
    rw [hW]
    rintro (ha | ha)
    · exact absurd (lt_of_lt_of_le ha hab) (lt_irrefl a)
    · exact lt_irrefl a ha
  set O := h '' Ioo (b - 1) (a + 1)
  have hOsub : ∀ s ∈ Ioo (b - 1) b, h s ∈ O := fun s hs =>
    ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩
  have hOsub' : ∀ s ∈ Ioo a (a + 1), h s ∈ O := fun s hs =>
    ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩
  obtain ⟨c₁, hc₁⟩ := end_ray_right hh he hIio hb
  obtain ⟨c₂, hc₂⟩ := end_ray_left hh he hIoi ha
  -- the two swept rays point in opposite directions
  have hopp : ∀ (t : ℝ), (∃ s ∈ Ioo (b - 1) b, φ s = t) → (∃ s ∈ Ioo a (a + 1), φ s = t) →
      False := by
    rintro t ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
    have := injOn_transition hh he (hIoi hs₂.1) (hIio hs₁.2) heq
    linarith [hs₁.2, hs₂.1]
  set L := e ⁻¹' Oᶜ
  have hLc : IsClosed L :=
    (hh.isOpenMap _ isOpen_Ioo).isClosed_compl.preimage he.continuous
  have hcover1 : ∀ t, (∃ s ∈ Ioo (b - 1) b, φ s = t) → t ∉ L := by
    rintro t ⟨s, hs, rfl⟩ ht
    exact ht (by rw [apply_transition he (hIio hs.2)]; exact hOsub s hs)
  have hcover2 : ∀ t, (∃ s ∈ Ioo a (a + 1), φ s = t) → t ∉ L := by
    rintro t ⟨s, hs, rfl⟩ ht
    exact ht (by rw [apply_transition he (hIoi hs.1)]; exact hOsub' s hs)
  have hLb : L ⊆ Icc (min c₁ c₂) (max c₁ c₂) := by
    intro t ht
    rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
    · exfalso
      exact hopp (max c₁ c₂ + 1) (h1 _ (by linarith [le_max_left c₁ c₂]))
        (h2 _ (by linarith [le_max_right c₁ c₂]))
    · constructor
      · by_contra hlt
        exact hcover2 t (h2 t (by linarith [min_le_right c₁ c₂])) ht
      · by_contra hlt
        exact hcover1 t (h1 t (by linarith [le_max_left c₁ c₂])) ht
    · constructor
      · by_contra hlt
        exact hcover1 t (h1 t (by linarith [min_le_left c₁ c₂])) ht
      · by_contra hlt
        exact hcover2 t (h2 t (by linarith [le_max_right c₁ c₂])) ht
    · exfalso
      exact hopp (min c₁ c₂ - 1) (h1 _ (by linarith [min_le_left c₁ c₂]))
        (h2 _ (by linarith [min_le_right c₁ c₂]))
  have hLk : IsCompact L := (isCompact_Icc.of_isClosed_subset hLc hLb)
  have heq : range h ∪ range e = h '' Icc (b - 1) (a + 1) ∪ e '' L := by
    apply Subset.antisymm
    · rintro x (⟨s, rfl⟩ | ⟨t, rfl⟩)
      · by_cases hs : s ∈ Icc (b - 1) (a + 1)
        · exact Or.inl ⟨s, hs, rfl⟩
        · right
          have hsW : s ∈ h ⁻¹' range e := by
            rw [hW]
            rcases not_and_or.mp hs with h1 | h1
            · left; show s < b; linarith [lt_of_not_ge h1]
            · right; show a < s; linarith [lt_of_not_ge h1]
          refine ⟨φ s, ?_, apply_transition he hsW⟩
          intro hO
          obtain ⟨s', hs', hs'eq⟩ := hO
          rw [apply_transition he hsW] at hs'eq
          have := hh.injective hs'eq
          subst this
          exact hs (Ioo_subset_Icc_self hs')
      · by_cases ht : t ∈ L
        · exact Or.inr ⟨t, ht, rfl⟩
        · left
          obtain ⟨s, hs, hst⟩ := not_not.mp ht
          exact ⟨s, Ioo_subset_Icc_self hs, hst⟩
    · rintro x (⟨s, -, rfl⟩ | ⟨t, -, rfl⟩)
      · exact Or.inl ⟨s, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
  rw [heq]
  exact (isCompact_Icc.image hh.continuous).union (hLk.image he.continuous)

end TwoRays
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section GlueGeneral
variable {X : Type*} [TopologicalSpace X] [T2Space X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.isOpenEmbedding_comp_neg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:756-758, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
omit [T2Space X] in
theorem isOpenEmbedding_comp_neg {f : ℝ → X} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (f ∘ Neg.neg) :=
  hf.comp (Homeomorph.neg ℝ).isOpenEmbedding

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.range_comp_neg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:761-762, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
omit [TopologicalSpace X] [T2Space X] in
theorem range_comp_neg (f : ℝ → X) : range (f ∘ Neg.neg) = range f :=
  (Homeomorph.neg ℝ).surjective.range_comp f

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.glue_Ioi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:764-789, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- Gluing along one end `Ioi a`, in either monotonicity direction. -/
theorem glue_Ioi {h e : ℝ → X} (hh : IsOpenEmbedding h) (he : IsOpenEmbedding e) {a : ℝ}
    (hW : h ⁻¹' range e = Ioi a) :
    ∃ h' : ℝ → X, IsOpenEmbedding h' ∧ range h' = range h ∪ range e := by
  have hc : ContinuousOn (transition h he) (Ioi a) := by
    have := continuousOn_transition hh he
    rwa [hW] at this
  have hi : InjOn (transition h he) (Ioi a) := by
    have := injOn_transition hh he
    rwa [hW] at this
  rcases strictMonoOn_or_strictAntiOn_Ioi hc hi with hmono | hanti
  · exact glue_Ioi_mono hh he hW hmono
  · have he' := isOpenEmbedding_comp_neg he
    have hW' : h ⁻¹' range (e ∘ Neg.neg) = Ioi a := by rw [range_comp_neg]; exact hW
    have htr : ∀ s ∈ Ioi a, transition h he' s = -transition h he s := by
      intro s hs
      have hsW : s ∈ h ⁻¹' range e := by rw [hW]; exact hs
      refine ((transition_eq_iff he').mp ?_).2
      simp only [comp_apply, neg_neg]
      exact (apply_transition he hsW).symm
    have hmono' : StrictMonoOn (transition h he') (Ioi a) := by
      intro x hx y hy hxy
      rw [htr x hx, htr y hy]
      exact neg_lt_neg (hanti hx hy hxy)
    obtain ⟨h', hh', hr⟩ := glue_Ioi_mono hh he' hW' hmono'
    exact ⟨h', hh', by rw [hr, range_comp_neg]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.glue_one_end, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:791-807, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- **Gluing along one end**: if the overlap of `h` with `e` is a single open ray, the two
charts glue to one chart whose range is the union of the ranges. -/
theorem glue_one_end {h e : ℝ → X} (hh : IsOpenEmbedding h) (he : IsOpenEmbedding e)
    (hW : (∃ a, h ⁻¹' range e = Ioi a) ∨ (∃ b, h ⁻¹' range e = Iio b)) :
    ∃ h' : ℝ → X, IsOpenEmbedding h' ∧ range h' = range h ∪ range e := by
  rcases hW with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact glue_Ioi hh he ha
  · have hh₂ := isOpenEmbedding_comp_neg hh
    have hW₂ : (h ∘ Neg.neg) ⁻¹' range e = Ioi (-b) := by
      ext s
      simp only [mem_preimage, comp_apply, mem_Ioi]
      have := congrArg (fun S : Set ℝ => -s ∈ S) hb
      simp only [mem_preimage, mem_Iio] at this
      rw [this]
      constructor <;> intro h <;> linarith
    obtain ⟨h', hh', hr⟩ := glue_Ioi hh₂ he hW₂
    exact ⟨h', hh', by rw [hr, range_comp_neg]⟩

end GlueGeneral
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section Classification

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.isOpenEmbedding_sub_exp_neg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:813-834, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- The chart `u ↦ a - exp (-u)` of the ray `Iio a`. -/
theorem isOpenEmbedding_sub_exp_neg (a : ℝ) :
    IsOpenEmbedding (fun u : ℝ => a - Real.exp (-u)) ∧
      range (fun u : ℝ => a - Real.exp (-u)) = Iio a := by
  have hc : Continuous (fun u : ℝ => a - Real.exp (-u)) := by fun_prop
  have hm : StrictMono (fun u : ℝ => a - Real.exp (-u)) := by
    intro x y hxy
    have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hc hm.injective fun V hV =>
    isOpen_image_of_strictMonoOn (U := univ) hc.continuousOn (hm.strictMonoOn univ) hV
      (subset_univ V), ?_⟩
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    show a - Real.exp (-u) < a
    linarith [Real.exp_pos (-u)]
  · intro ht
    have ht' : 0 < a - t := sub_pos.mpr ht
    refine ⟨-Real.log (a - t), ?_⟩
    simp only [neg_neg, Real.exp_log ht']
    ring

end Classification
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section Classification
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.range_ne_univ_of_isOpenEmbedding, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:839-845, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
omit [T2Space X] [ConnectedSpace X] in
/-- A chart of a compact space is not onto. -/
theorem range_ne_univ_of_isOpenEmbedding {h : ℝ → X} (hh : IsOpenEmbedding h) :
    range h ≠ univ := by
  intro hr
  have hk : IsCompact (h '' univ) := by rw [image_univ, hr]; exact isCompact_univ
  have : IsCompact (univ : Set ℝ) := hh.isEmbedding.isCompact_iff.mpr hk
  exact noncompact_univ ℝ this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.nonempty_homeomorph_sphere_of_chart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:848-854, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
omit [ConnectedSpace X] in
/-- The one-point removal endgame: a chart whose range misses exactly one point makes `X` a
circle. -/
theorem nonempty_homeomorph_sphere_of_chart {h : ℝ → X} (hh : IsOpenEmbedding h) {x₀ : X}
    (hr : range h = {x₀}ᶜ) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq x₀ h hh.isEmbedding hr).symm.trans
    (onePointEquivSphereOfFinrankEq (by simp))⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.exists_chart_compl_singleton, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:856-972, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- **Closing the circle**: if `h` and `e` overlap in two rays, some chart has range `X` minus
a point. -/
theorem exists_chart_compl_singleton {h e : ℝ → X} (hh : IsOpenEmbedding h)
    (he : IsOpenEmbedding e) (hne : ¬ range e ⊆ range h) (hne' : ¬ range h ⊆ range e)
    {a b : ℝ} (hab : b ≤ a) (hW : h ⁻¹' range e = Iio b ∪ Ioi a) :
    ∃ (h' : ℝ → X) (x₀ : X), IsOpenEmbedding h' ∧ range h' = {x₀}ᶜ := by
  have hX : range h ∪ range e = univ :=
    (IsClopen.eq_univ ⟨(isCompact_union_of_two_rays hh he hab hW).isClosed,
      hh.isOpen_range.union he.isOpen_range⟩ ⟨h 0, Or.inl ⟨0, rfl⟩⟩)
  -- the overlap seen from `e`
  have hW'o : IsOpen (e ⁻¹' range h) := hh.isOpen_range.preimage he.continuous
  have hW'nu : e ⁻¹' range h ≠ univ := fun hu => hne (fun _ ⟨t, ht⟩ => ht ▸ (hu.symm ▸
    mem_univ t : t ∈ e ⁻¹' range h))
  rcases shape_of_rays hW'o hW'nu (fun s hs => overlap_ray he hh hne' hs) with
    hW'0 | ⟨a', ha'⟩ | ⟨b', hb'⟩ | ⟨b', a', hab', hW'⟩
  · exfalso
    obtain ⟨s, hs⟩ : (h ⁻¹' range e).Nonempty := by
      rw [hW]
      exact ⟨b - 1, Or.inl (by show b - 1 < b; linarith)⟩
    obtain ⟨t, ht⟩ := hs
    have : t ∈ e ⁻¹' range h := ⟨s, ht.symm⟩
    rw [hW'0] at this
    exact this
  · exfalso
    obtain ⟨g, hg, hgr⟩ := glue_one_end he hh (Or.inl ⟨a', ha'⟩)
    exact range_ne_univ_of_isOpenEmbedding hg (by rw [hgr, union_comm, hX])
  · exfalso
    obtain ⟨g, hg, hgr⟩ := glue_one_end he hh (Or.inr ⟨b', hb'⟩)
    exact range_ne_univ_of_isOpenEmbedding hg (by rw [hgr, union_comm, hX])
  · have ha'W : a' ∉ e ⁻¹' range h := by
      rw [hW']
      rintro (h1 | h1)
      · exact absurd (lt_of_lt_of_le h1 hab') (lt_irrefl a')
      · exact lt_irrefl a' h1
    have hmemX : ∀ y : X, y ∈ range h ∨ y ∈ range e := fun y => by
      have : y ∈ range h ∪ range e := hX ▸ mem_univ y
      exact this
    rcases eq_or_lt_of_le hab' with heq | hlt
    · -- the complement of `range h` is the single point `e a'`
      refine ⟨h, e a', hh, ?_⟩
      ext y
      simp only [mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro hy rfl
        exact ha'W hy
      · intro hy
        rcases hmemX y with hyh | ⟨t, rfl⟩
        · exact hyh
        · have htW : t ∈ e ⁻¹' range h := by
            rw [hW']
            rcases lt_trichotomy t a' with h1 | h1 | h1
            · left; show t < b'; rw [heq]; exact h1
            · exact absurd (congrArg e h1) hy
            · right; exact h1
          exact htW
    · -- glue `h` with `e` restricted to `Iio a'`
      obtain ⟨hk, hkr⟩ := isOpenEmbedding_sub_exp_neg a'
      set k : ℝ → ℝ := fun u => a' - Real.exp (-u)
      have hê : IsOpenEmbedding (e ∘ k) := he.comp hk
      have hrê : range (e ∘ k) = e '' Iio a' := by rw [range_comp, hkr]
      have hb'W : b' ∉ e ⁻¹' range h := by
        rw [hW']
        rintro (h1 | h1)
        · exact lt_irrefl b' h1
        · linarith [hlt, h1.out]
      have hne₂ : ¬ range (e ∘ k) ⊆ range h := fun hsub =>
        hb'W (hsub (by rw [hrê]; exact ⟨b', hlt, rfl⟩))
      have hnu₂ : h ⁻¹' range (e ∘ k) ≠ univ := fun hu => hne' (fun _ ⟨s, hs⟩ => by
        have : s ∈ h ⁻¹' range (e ∘ k) := hu.symm ▸ mem_univ s
        obtain ⟨u, hu'⟩ := this
        rw [← hs, ← hu']
        exact ⟨k u, rfl⟩)
      have hcompl : range h ∪ range (e ∘ k) = {e a'}ᶜ := by
        ext y
        simp only [mem_union, mem_compl_iff, mem_singleton_iff, hrê]
        constructor
        · rintro (hyh | ⟨t, ht, rfl⟩) hy
          · rw [hy] at hyh
            exact ha'W hyh
          · exact absurd (he.injective hy) (ne_of_lt ht)
        · intro hy
          rcases hmemX y with hyh | ⟨t, rfl⟩
          · exact Or.inl hyh
          · rcases lt_trichotomy t a' with h1 | h1 | h1
            · exact Or.inr ⟨t, h1, rfl⟩
            · exact absurd (congrArg e h1) hy
            · left
              have : t ∈ e ⁻¹' range h := by rw [hW']; exact Or.inr h1
              exact this
      have hW₂o : IsOpen (h ⁻¹' range (e ∘ k)) := hê.isOpen_range.preimage hh.continuous
      rcases shape_of_rays hW₂o hnu₂ (fun s hs => overlap_ray hh hê hne₂ hs) with
        hW₂0 | hone | hone | ⟨b₂, a₂, hab₂, hW₂⟩
      · exfalso
        have hbW : b' - 1 ∈ e ⁻¹' range h := by rw [hW']; exact Or.inl (by
          show b' - 1 < b'; linarith)
        obtain ⟨s, hs⟩ := hbW
        have : s ∈ h ⁻¹' range (e ∘ k) := by
          rw [hrê]
          exact ⟨b' - 1, by show b' - 1 < a'; linarith, hs.symm⟩
        rw [hW₂0] at this
        exact this
      · obtain ⟨g, hg, hgr⟩ := glue_one_end hh hê (Or.inl hone)
        exact ⟨g, e a', hg, hgr.trans hcompl⟩
      · obtain ⟨g, hg, hgr⟩ := glue_one_end hh hê (Or.inr hone)
        exact ⟨g, e a', hg, hgr.trans hcompl⟩
      · exfalso
        have hk' := isCompact_union_of_two_rays hh hê hab₂ hW₂
        rw [hcompl] at hk'
        have hopen : IsOpen ({e a'} : Set X) := by
          rw [← compl_compl ({e a'} : Set X)]
          exact hk'.isClosed.isOpen_compl
        have hpt : IsOpen ({a'} : Set ℝ) := by
          have := hopen.preimage he.continuous
          rwa [show e ⁻¹' {e a'} = {a'} from by
            ext t; simp only [mem_preimage, mem_singleton_iff]
            exact he.injective.eq_iff] at this
        exact not_isOpen_singleton a' hpt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.nonempty_homeomorph_sphere_of_locally_real, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:974-1046, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- **Classification of compact connected 1-manifolds**: a compact connected Hausdorff space in
which every point has an open neighbourhood homeomorphic to `ℝ` is homeomorphic to the unit
circle. -/
theorem nonempty_homeomorph_sphere_of_locally_real
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ)) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  -- charts
  have hchart : ∀ x : X, ∃ e : ℝ → X, IsOpenEmbedding e ∧ x ∈ range e := by
    intro x
    obtain ⟨U, hU, hxU, ⟨φ⟩⟩ := hloc x
    refine ⟨Subtype.val ∘ φ.symm, hU.isOpenEmbedding_subtypeVal.comp
      φ.symm.isOpenEmbedding, ⟨φ ⟨x, hxU⟩, by simp⟩⟩
  choose e he hxe using hchart
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => range (e x))
    (fun x => (he x).isOpen_range) (fun x _ => mem_iUnion.mpr ⟨x, hxe x⟩)
  -- the measure: charts of the finite cover not inside the current chart
  let m : (ℝ → X) → ℕ := fun h => (t.filter fun x => ¬ range (e x) ⊆ range h).card
  have key : ∀ n, ∀ h : ℝ → X, IsOpenEmbedding h → m h = n →
      ∃ (h' : ℝ → X) (x₀ : X), IsOpenEmbedding h' ∧ range h' = {x₀}ᶜ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro h hh hm
    have hR : range h ≠ univ := range_ne_univ_of_isOpenEmbedding hh
    -- a frontier point of `range h`
    have hnc : ¬ IsClosed (range h) := fun hc =>
      hR (IsClopen.eq_univ ⟨hc, hh.isOpen_range⟩ ⟨h 0, 0, rfl⟩)
    obtain ⟨x, hxcl, hxR⟩ : ∃ x ∈ closure (range h), x ∉ range h := by
      by_contra hcon
      push Not at hcon
      exact hnc (closure_subset_iff_isClosed.mp hcon)
    obtain ⟨i, hit, hxi⟩ : ∃ i ∈ t, x ∈ range (e i) := by
      have := ht (mem_univ x)
      simp only [mem_iUnion] at this
      obtain ⟨i, hi, hxi⟩ := this
      exact ⟨i, hi, hxi⟩
    have hmeet : (range (e i) ∩ range h).Nonempty :=
      mem_closure_iff.mp hxcl _ (he i).isOpen_range hxi
    have hnot : ¬ range (e i) ⊆ range h := fun hs => hxR (hs hxi)
    -- measure drop when the new range contains the old one and `range (e i)`
    have hdrop : ∀ g : ℝ → X, range h ⊆ range g → range (e i) ⊆ range g → m g < m h := by
      intro g hRg hig
      apply Finset.card_lt_card
      refine ⟨fun j hj => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, fun hs => hj.2 (hs.trans hRg)⟩
      · have := hsub (Finset.mem_filter.mpr ⟨hit, hnot⟩)
        exact (Finset.mem_filter.mp this).2 hig
    by_cases hsub : range h ⊆ range (e i)
    · exact ih (m (e i)) (hm ▸ hdrop (e i) hsub subset_rfl) (e i) (he i) rfl
    · have hWo : IsOpen (h ⁻¹' range (e i)) := (he i).isOpen_range.preimage hh.continuous
      have hWnu : h ⁻¹' range (e i) ≠ univ := fun hu => hsub (fun _ ⟨s, hs⟩ => by
        have : s ∈ h ⁻¹' range (e i) := hu.symm ▸ mem_univ s
        rw [← hs]
        exact this)
      rcases shape_of_rays hWo hWnu (fun s hs => overlap_ray hh (he i) hnot hs) with
        hW0 | hone | hone | ⟨b, a, hab, hW⟩
      · exfalso
        obtain ⟨y, ⟨t', rfl⟩, ⟨s, hs⟩⟩ := hmeet
        have : s ∈ h ⁻¹' range (e i) := ⟨t', hs.symm⟩
        rw [hW0] at this
        exact this
      · obtain ⟨g, hg, hgr⟩ := glue_one_end hh (he i) (Or.inl hone)
        exact ih (m g) (hm ▸ hdrop g (hgr ▸ subset_union_left) (hgr ▸ subset_union_right))
          g hg rfl
      · obtain ⟨g, hg, hgr⟩ := glue_one_end hh (he i) (Or.inr hone)
        exact ih (m g) (hm ▸ hdrop g (hgr ▸ subset_union_left) (hgr ▸ subset_union_right))
          g hg rfl
      · exact exists_chart_compl_singleton hh (he i) hnot hsub hab hW
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨h', y₀, hh', hr⟩ := key _ (e x₀) (he x₀) rfl
  exact nonempty_homeomorph_sphere_of_chart hh' hr

end Classification
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section ChartedBridge

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.iooOrderIsoNegOneOne, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:1052-1080, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- An affine order isomorphism of an open interval onto `Ioo (-1) 1`. -/
def iooOrderIsoNegOneOne {a b : ℝ} (hab : a < b) : Ioo a b ≃o Ioo (-1 : ℝ) 1 where
  toFun x := ⟨(2 * x - a - b) / (b - a), by
    have hba : 0 < b - a := sub_pos.mpr hab
    constructor
    · rw [lt_div_iff₀ hba]; linarith [x.2.1]
    · rw [div_lt_iff₀ hba]; linarith [x.2.2]⟩
  invFun y := ⟨((b - a) * y + a + b) / 2, by
    have hba : 0 < b - a := sub_pos.mpr hab
    constructor
    · nlinarith [y.2.1]
    · nlinarith [y.2.2]⟩
  left_inv x := by
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    ext
    simp only
    field_simp
    ring
  right_inv y := by
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    ext
    simp only
    field_simp
    ring
  map_rel_iff' {x y} := by
    have hba : 0 < b - a := sub_pos.mpr hab
    change (2 * (x : ℝ) - a - b) / (b - a) ≤ (2 * (y : ℝ) - a - b) / (b - a) ↔ (x : ℝ) ≤ y
    rw [div_le_div_iff_of_pos_right hba]
    constructor <;> intro h <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.nonempty_Ioo_homeomorph_real, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:1082-1084, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- An open interval is homeomorphic to `ℝ`. -/
theorem nonempty_Ioo_homeomorph_real {a b : ℝ} (hab : a < b) : Nonempty (Ioo a b ≃ₜ ℝ) :=
  ⟨((iooOrderIsoNegOneOne hab).trans (orderIsoIooNegOneOne ℝ).symm).toHomeomorph⟩

end ChartedBridge
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter
section ChartedBridge
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.exists_open_homeomorph_real, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifold.lean:1088-1110, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifold.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit ed78ba7,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifold.lean.
/-- In a space charted on `ℝ`, every point has an open neighbourhood homeomorphic to `ℝ`. -/
theorem exists_open_homeomorph_real [ChartedSpace ℝ X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  set c := chartAt ℝ x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp c.open_target (c x) (mem_chart_target ℝ x)
  have hI : Ioo (c x - ε) (c x + ε) ⊆ c.target := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  set U := c.source ∩ c ⁻¹' Ioo (c x - ε) (c x + ε)
  have hU : IsOpen U := c.isOpen_inter_preimage isOpen_Ioo
  have hxU : x ∈ U := ⟨mem_chart_source ℝ x, by constructor <;> linarith⟩
  have himg : c '' U = Ioo (c x - ε) (c x + ε) := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy.2
    · intro ht
      exact ⟨c.symm t, ⟨c.map_target (hI ht), by rw [mem_preimage, c.right_inv (hI ht)]; exact ht⟩,
        c.right_inv (hI ht)⟩
  obtain ⟨φ⟩ := nonempty_Ioo_homeomorph_real (show c x - ε < c x + ε by linarith)
  exact ⟨U, hU, hxU, ⟨(c.homeomorphOfImageSubsetSource inter_subset_left himg).trans φ⟩⟩

end ChartedBridge
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

end
