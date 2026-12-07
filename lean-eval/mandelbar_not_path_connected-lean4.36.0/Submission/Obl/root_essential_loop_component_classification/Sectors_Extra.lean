import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Sectors_Arg
import Submission.Obl.root_essential_loop_component_classification.Combinatorics

/-!
# Sector curves: closedness, values at escaping points, the map `f`, arcs of a star
(helper for `Sectors.lean`)
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification.SectorsAux

open LeanEval.ComplexAnalysis

noncomputable section

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-! ### Closedness -/

theorem isClosed_of_compact_parts {S : Set ℂ}
    (h : ∀ M : ℝ, ∃ K, IsCompact K ∧ K ⊆ S ∧ ∀ z ∈ S, ‖z‖ ≤ M → z ∈ K) : IsClosed S := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨K, hK, hKS, hSK⟩ := h (‖z‖ + 1)
  have hz' : z ∈ closure (S ∩ Metric.closedBall 0 (‖z‖ + 1)) := by
    rw [mem_closure_iff_nhds] at hz ⊢
    intro U hU
    obtain ⟨x, hxU, hxS⟩ := hz (U ∩ Metric.ball z 1) (inter_mem hU (Metric.ball_mem_nhds z one_pos))
    refine ⟨x, hxU.1, hxS, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hxU.2
    rw [Metric.mem_ball, dist_eq_norm] at h1
    have h2 : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by
      calc ‖x‖ = ‖z + (x - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖x - z‖ := norm_add_le _ _
    linarith
  have hsub : S ∩ Metric.closedBall 0 (‖z‖ + 1) ⊆ K := fun x hx =>
    hSK x hx.1 (by simpa using hx.2)
  exact hKS (hK.isClosed.closure_subset_iff.mpr hsub hz')

theorem isClosed_potGe (hB : BoettcherHyp c b) {r : ℝ} (hr : 0 < r) : IsClosed (potGe b r) := by
  apply isClosed_of_compact_parts
  intro M
  obtain ⟨ρ₁, hρ₁, hρ₁M⟩ := norm_Bpt_ge hB M
  refine ⟨(fun q : ℝ × ℝ => Bpt b q.1 q.2) '' (Icc r (max r ρ₁) ×ˢ Icc 0 1), ?_, ?_, ?_⟩
  · exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((continuousOn_Bpt hB).mono fun q hq => lt_of_lt_of_le hr hq.1.1)
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.1, q.2, hq.1.1, rfl⟩
  · rintro z ⟨ρ, φ, hρ, rfl⟩ hz
    have hρ1 : ρ < ρ₁ := by
      by_contra h
      have := hρ₁M ρ φ (not_lt.mp h)
      linarith
    refine ⟨(ρ, Int.fract φ), ⟨⟨hρ, le_trans hρ1.le (le_max_right _ _)⟩,
      ⟨Int.fract_nonneg φ, (Int.fract_lt_one φ).le⟩⟩, ?_⟩
    simp only
    have := Bpt_add_int (b := b) ρ φ (-⌊φ⌋)
    rw [← this]
    congr 1
    rw [Int.fract]
    push_cast; ring

theorem rayS_eq_image {p : ℂ} {α : ℝ} : rayS b p α = rayPt b p α '' Ici 0 := by
  ext z
  constructor
  · rintro (rfl | ⟨ρ, hρ, rfl⟩)
    · exact ⟨0, self_mem_Ici, rayPt_of_nonpos le_rfl⟩
    · exact ⟨ρ, hρ.le, rayPt_of_pos hρ⟩
  · rintro ⟨ρ, -, rfl⟩
    exact rayPt_mem_rayS _ _ _ _

theorem isPreconnected_rayS (hB : BoettcherHyp c b) {p : ℂ} {α : ℝ} (hα : RayLands b α p) :
    IsPreconnected (rayS b p α) := by
  rw [rayS_eq_image]
  exact isPreconnected_Ici.image _ (continuous_rayPt hB hα).continuousOn

theorem isClosed_rayS (hB : BoettcherHyp c b) {p : ℂ} {α : ℝ} (hα : RayLands b α p) :
    IsClosed (rayS b p α) := by
  apply isClosed_of_compact_parts
  intro M
  obtain ⟨ρ₁, hρ₁, hρ₁M⟩ := norm_Bpt_ge hB M
  refine ⟨rayPt b p α '' Icc 0 ρ₁, isCompact_Icc.image (continuous_rayPt hB hα), ?_, ?_⟩
  · rintro _ ⟨ρ, -, rfl⟩; exact rayPt_mem_rayS _ _ _ _
  · rintro z (rfl | ⟨ρ, hρ, rfl⟩) hz
    · exact ⟨0, ⟨le_rfl, hρ₁.le⟩, rayPt_of_nonpos le_rfl⟩
    · have hρ1 : ρ < ρ₁ := by
        by_contra h
        have := hρ₁M ρ α (not_lt.mp h)
        linarith
      exact ⟨ρ, ⟨hρ.le, hρ1.le⟩, rayPt_of_pos hρ⟩

/-! ### Values of the winding number at escaping points -/

theorem windN_secC_Bpt (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) (hαβ : α < β) (hβα : β ≤ α + 1) (hr : 0 < r) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hnot : Bpt b ρ φ ∉ range (secC b p α β r)) :
    windN (fun t => secC b p α β r t - Bpt b ρ φ) 0 3 = 0 ∨
      windN (fun t => secC b p α β r t - Bpt b ρ φ) 0 3 = -1 := by
  rcases le_or_gt r ρ with h | h
  · left
    apply windN_eq_of_argCh
    rw [argCh_secC_high hB hα hβ hr hαβ.le h hnot]; simp
  set k : ℤ := ⌊α + 1 - φ⌋ with hk
  have hk1 : (k : ℝ) ≤ α + 1 - φ := Int.floor_le _
  have hk2 : α + 1 - φ < k + 1 := Int.lt_floor_add_one _
  have hψ : Bpt b ρ (φ + k) = Bpt b ρ φ := Bpt_add_int ρ φ k
  rw [← hψ] at hnot ⊢
  rcases eq_or_lt_of_le (show φ + k ≤ α + 1 by linarith) with h1 | h1
  · exfalso; apply hnot
    rw [h1, Bpt_add_one]
    exact Bpt_mem_range_secC_α hr hρ h.le
  rcases lt_trichotomy (φ + k) β with h2 | h2 | h2
  · right
    apply windN_eq_of_argCh
    rw [argCh_secC_inside hB hα hβ hαβ hβα hr hρ h (by linarith) h2]; push_cast; ring
  · exfalso; apply hnot
    rw [h2]
    exact Bpt_mem_range_secC_β hr hρ h.le
  · left
    apply windN_eq_of_argCh
    rw [argCh_secC_outside hB hα hβ hr hαβ.le hρ h2 h1]; simp

/-! ### The map `f` -/

theorem tantibar_eq_tantibar_iff {v w : ℂ} :
    Tantibar c v = Tantibar c w ↔ v = w ∨ v = -w := by
  unfold Tantibar
  constructor
  · intro h
    have h1 : (starRingEnd ℂ v) ^ 2 = (starRingEnd ℂ w) ^ 2 := by linear_combination h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h2 | h2
    · left; exact (starRingEnd ℂ).injective h2
    · right; apply (starRingEnd ℂ).injective; rw [h2, map_neg]
  · rintro (rfl | rfl)
    · rfl
    · simp [map_neg]

theorem tantibar_rayPt (hB : BoettcherHyp c b) {p : ℂ} {α ρ : ℝ} :
    Tantibar c (rayPt b p α ρ) = rayPt b (Tantibar c p) (-2 * α) (2 * ρ) := by
  unfold rayPt
  by_cases h : 0 < ρ
  · rw [if_pos h, if_pos (by linarith), tantibar_Bpt hB h]
  · rw [if_neg h, if_neg (by linarith)]

theorem tantibar_secC (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ} (hr : 0 < r) (t : ℝ) :
    Tantibar c (secC b p α β r t) = secC b (Tantibar c p) (-2 * α) (-2 * β) (2 * r) t := by
  unfold secC secCurve
  split_ifs
  · rw [tantibar_rayPt hB]; congr 1; ring
  · rw [tantibar_rayPt hB]; congr 1; ring
  · rw [tantibar_Bpt hB hr]; congr 1; ring

theorem tantibar_not_mem_rayS (hB : BoettcherHyp c b) {p : ℂ} {α : ℝ} {w : ℂ}
    (hw : w ∉ rayS b p α) (hw' : -w ∉ rayS b p α) :
    Tantibar c w ∉ rayS b (Tantibar c p) (-2 * α) := by
  rintro (h | ⟨ρ, hρ, h⟩)
  · rcases tantibar_eq_tantibar_iff.mp h with h1 | h1
    · exact hw (h1 ▸ mem_insert _ _)
    · exact hw' (by rw [h1, neg_neg]; exact mem_insert _ _)
  · have h2 : Bpt b ρ (-2 * α) = Tantibar c (Bpt b (ρ / 2) α) := by
      rw [tantibar_Bpt hB (by linarith)]; congr 1; ring
    rw [h2] at h
    rcases tantibar_eq_tantibar_iff.mp h with h1 | h1
    · exact hw (h1 ▸ mem_insert_of_mem _ ⟨ρ / 2, by linarith, rfl⟩)
    · exact hw' (by rw [h1, neg_neg]; exact mem_insert_of_mem _ ⟨ρ / 2, by linarith, rfl⟩)

theorem tantibar_not_mem_potGe (hB : BoettcherHyp c b) {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : w ∉ potGe b r) (hw' : -w ∉ potGe b r) :
    Tantibar c w ∉ potGe b (2 * r) := by
  rintro ⟨ρ, φ, hρ, h⟩
  have h2 : Bpt b ρ φ = Tantibar c (Bpt b (ρ / 2) (-φ / 2)) := by
    rw [tantibar_Bpt hB (by linarith)]; congr 1 <;> ring
  rw [h2] at h
  rcases tantibar_eq_tantibar_iff.mp h with h1 | h1
  · exact hw ⟨ρ / 2, -φ / 2, by linarith, h1⟩
  · exact hw' ⟨ρ / 2, -φ / 2, by linarith, by rw [h1, neg_neg]⟩

theorem argCh_tantibar {γ : ℝ → ℂ} (hγ : Continuous γ) {w : ℂ} (h1 : ∀ t, γ t - w ≠ 0)
    (h2 : ∀ t, γ t - -w ≠ 0) (a b : ℝ) :
    argCh (fun t => Tantibar c (γ t) - Tantibar c w) a b =
      conj (argCh (fun t => γ t - w) a b + argCh (fun t => γ t - -w) a b) := by
  have heq : (fun t => Tantibar c (γ t) - Tantibar c w) =
      fun t => conj ((γ t - w) * (γ t - -w)) := by
    funext t; simp only [Tantibar, map_mul, map_sub, map_neg]; ring
  have hc1 : Continuous (fun t => γ t - w) := hγ.sub continuous_const
  have hc2 : Continuous (fun t => γ t - -w) := hγ.sub continuous_const
  rw [heq, argCh_conj (g := fun t => (γ t - w) * (γ t - -w)) (hc1.mul hc2)
    (fun t => mul_ne_zero (h1 t) (h2 t)), argCh_mul hc1 h1 hc2 h2]

theorem argCh_secC_swap (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) (hr : 0 < r) {w : ℂ} (hw : w ∉ rayS b p α ∪ rayS b p β)
    (hwP : w ∉ potGe b r) :
    argCh (fun t => secC b p β α r t - w) 0 3 = - argCh (fun t => secC b p α β r t - w) 0 3 := by
  rw [argCh_secC hB hα hβ hr hw hwP, argCh_secC hB hβ hα hr (by rwa [union_comm]) hwP,
    argCh_swap _ α β]
  ring

/-- The core computation for the `f`-identities. -/
theorem argCh_secC_tantibar (hB : BoettcherHyp c b) {p : ℂ} {α β : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ∉ rayS b p α ∪ rayS b p β)
    (hw' : -w ∉ rayS b p α ∪ rayS b p β) (hwR : w ∉ potGe b R) (hwR' : -w ∉ potGe b R) :
    argCh (fun t => secC b (Tantibar c p) (-2 * α) (-2 * β) (2 * R) t - Tantibar c w) 0 3 =
      -(((windN (fun t => secC b p α β R t - w) 0 3 +
        windN (fun t => secC b p α β R t - -w) 0 3 : ℤ) : ℂ) * (2 * Real.pi * I)) := by
  have hγ := continuous_secC hB hα hβ hR
  have h1 := secC_ne (b := b) (p := p) (α := α) (β := β) hw hwR
  have h2 := secC_ne (b := b) (p := p) (α := α) (β := β) hw' hwR'
  have hab := secC_zero_eq_three (b := b) (p := p) (α := α) (β := β) hR
  have e := argCh_tantibar (c := c) hγ h1 h2 0 3
  simp only [tantibar_secC hB hR] at e
  rw [e, argCh_eq_windN (g := fun t => secC b p α β R t - w) (hγ.sub continuous_const) h1
      (by simp only [hab]),
    argCh_eq_windN (g := fun t => secC b p α β R t - -w) (hγ.sub continuous_const) h2
      (by simp only [hab])]
  simp only [map_add, map_mul, map_intCast, Complex.conj_I, map_ofNat, Complex.conj_ofReal]
  push_cast
  ring

/-! ### The arcs of a finite star -/

theorem next_injOn_aux {L : Finset (ZMod 1023)} {s s' : ZMod 1023} (hs : s ∈ L) (hs' : s' ∈ L)
    (h : next L s = next L s') (hlt : gap L s < gap L s') : False := by
  have hle : gap L s' ≤ 1023 := gap_le hs'
  have hpos : 0 < gap L s := gap_pos hs
  have hd : s - s' = ((gap L s' - gap L s : ℕ) : ZMod 1023) := by
    unfold next at h
    rw [Nat.cast_sub hlt.le]
    linear_combination h
  apply not_mem_of_inOpenArc hs' (u := s) _ hs
  unfold inOpenArc
  rw [hd, ZMod.val_cast_of_lt (by omega)]
  omega

theorem next_injOn {L : Finset (ZMod 1023)} : Set.InjOn (next L) L := by
  intro s hs s' hs' h
  rcases lt_trichotomy (gap L s) (gap L s') with hlt | heq | hlt
  · exact (next_injOn_aux hs hs' h hlt).elim
  · unfold next at h; rw [heq] at h; exact add_right_cancel h
  · exact (next_injOn_aux hs' hs h.symm hlt).elim

theorem image_next {L : Finset (ZMod 1023)} : L.image (next L) = L := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact next_mem hs
  · rw [Finset.card_image_of_injOn next_injOn]

theorem sum_next {M : Type*} [AddCommMonoid M] {L : Finset (ZMod 1023)} (G : ZMod 1023 → M) :
    ∑ s ∈ L, G (next L s) = ∑ s ∈ L, G s := by
  conv_rhs => rw [← image_next (L := L)]
  rw [Finset.sum_image next_injOn]

theorem val_next {L : Finset (ZMod 1023)} (s : ZMod 1023) :
    (next L s).val = (s.val + gap L s) % 1023 := by
  unfold next
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

end

end Submission.Obl.root_essential_loop_component_classification.SectorsAux
