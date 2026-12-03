import Submission.Obl.br3_selected_profile_affine_block_laws.GroupedBlockBlowup

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Set AnalyticCertificate
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem sortedBlockDirection_lift (m B : ℝ) (depth : Fin 4 → ℝ) :
    sortedBlockDirection m B (fun j => depth (physicalDataOrder m j)) = Fin.snoc depth B := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [sortedBlockDirection, Fin.snoc_last]
  · simp only [sortedBlockDirection, Fin.snoc_castSucc, physicalDataOrder_involutive]

/-- Coordinate compatibility needed to use one physical block construction
for both the sorted and the tied clock setting. -/
def HasPhysicalBlockCoordinates {m τ : ℝ} {g : (Fin 5 → ℝ) → ℝ}
    (P : AmbientPresentation m g τ) : Prop :=
  (∀ (q : ℝ × ℝ) (h B : ℝ) (depth : Fin P.σ.n → ℝ),
    P.f (P.σ.plane q + h • Fin.snoc depth B) =
      g (Fin.snoc (fun j => matchedApertureDepths m q.1 q.2 j + h * depth (P.σ.ι j))
        (q.2 + h * B)) + τ) ∧
  (∀ B : ℝ, 1 ≤ B → 1 ≤ m * B → ∀ depth : Fin P.σ.n → ℝ,
    (∀ i, depth i ∈ Icc (0 : ℝ) 1) → Fin.snoc depth B ∈ P.σ.cone)

/-- The original physical profile, in its actual sorted/grouped ambient
presentation, has exactly the coordinates used by the finite shear. -/
theorem physicalAmbient_has_block_coordinates {m : ℝ} {K : NNReal}
    {g : (Fin 5 → ℝ) → ℝ} (hm : 0 < m)
    (hg : MatchedProfileBounds m g) (hglip : LipschitzWith K g) (τ : ℝ) :
    HasPhysicalBlockCoordinates (physicalAmbientPresentation hm hg hglip τ) := by
  by_cases hne : m = 1
  · subst m
    have heq : physicalAmbientPresentation hm hg hglip τ = tiedAmbientPresentation hg hglip τ := by
      simp [physicalAmbientPresentation]
    rw [heq]
    dsimp only [HasPhysicalBlockCoordinates, tiedAmbientPresentation]
    constructor
    · intro q h B depth
      change g (groupedDepth (tiedClockSetting.plane q + h • Fin.snoc depth B)) + τ = _
      have hd : groupedBlockDepth depth = fun j => depth (tiedClockSetting.ι j) := by
        ext j
        fin_cases j <;> rfl
      rw [groupedDepth_plane_add_block, hd]
    · intro B hB _ depth hd
      exact groupedBlockDirection_cube_mem_cone hB depth hd
  · have heq : physicalAmbientPresentation hm hg hglip τ =
        sortedAmbientPresentation hm hne hg hglip τ := by
      simp [physicalAmbientPresentation, hne]
    rw [heq]
    dsimp only [HasPhysicalBlockCoordinates, sortedAmbientPresentation]
    constructor
    · intro q h B depth
      change g (sortedDepthIsometry m
        ((sortedClockSetting m hm hne).plane q + h • Fin.snoc depth B)) + τ = _
      rw [← sortedBlockDirection_lift m B depth, sortedDepth_plane_add_block hm hne]
    · intro B hB hmB depth hd
      have H := sortedBlockDirection_cube_mem_cone hm hne hB hmB
        (fun j => depth (physicalDataOrder m j)) (fun j => hd (physicalDataOrder m j))
      rwa [sortedBlockDirection_lift] at H

theorem constantBlockDirection_mem_cone {m : ℝ} (σ : ClockSetting m) (a : ℝ) :
    Fin.snoc (fun _ => a) 0 ∈ σ.cone := by
  intro j k _
  simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_self, mul_zero, le_refl]

/-- All grouped coordinate-prefix limits, and both information defects,
follow from the same inward affine sequence. The data rates are the actual
group rates, including the unsplit middle rate when the clocks are tied. -/
theorem AmbientPresentation.exists_lifted_affine_limits
    {m τ : ℝ} {g : (Fin 5 → ℝ) → ℝ} (P : AmbientPresentation m g τ)
    (HP : HasPhysicalBlockCoordinates P) {q : ℝ × ℝ}
    {A : Fin P.σ.n → ℝ} {D : ℝ}
    (H : IsBlowup P.σ P.f (P.σ.plane q) A D) :
    ∃ h : ℕ → ℝ, (∀ l, 0 < h l) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ B : ℝ, 1 ≤ B → 1 ≤ m * B →
        (∀ (i : Fin P.σ.n) (α : ℝ), α ∈ Icc (0 : ℝ) 1 →
          Tendsto (fun l => physicalBlockIncrement g m q.1 q.2 B (h l)
            (fun j => (Pi.single i α : Fin P.σ.n → ℝ) (P.σ.ι j))) atTop (𝓝 (A i * α))) ∧
        Tendsto (fun l =>
          |physicalBlockIncrement g m q.1 q.2 0 (h l) (fun _ => 1) -
            physicalBlockIncrement g m q.1 q.2 B (h l) (fun _ => 1)|) atTop (𝓝 0) ∧
        Tendsto (fun l =>
          (∑ i : Fin P.σ.n, physicalBlockIncrement g m q.1 q.2 B (h l)
            (fun j => (Pi.single i 1 : Fin P.σ.n → ℝ) (P.σ.ι j))) -
            physicalBlockIncrement g m q.1 q.2 B (h l) (fun _ => 1)) atTop (𝓝 0) := by
  obtain ⟨h, hpos, hlim, hall⟩ := H.exists_increment_limits
  have hinc (B : ℝ) (depth old : Fin P.σ.n → ℝ)
      (hd : Fin.snoc depth B ∈ P.σ.cone) (ho : Fin.snoc old B ∈ P.σ.cone) :
      Tendsto (fun l =>
        (g (Fin.snoc (fun j => matchedApertureDepths m q.1 q.2 j + h l * depth (P.σ.ι j))
            (q.2 + h l * B)) -
          g (Fin.snoc (fun j => matchedApertureDepths m q.1 q.2 j + h l * old (P.σ.ι j))
            (q.2 + h l * B))) / h l) atTop (𝓝 (∑ i, A i * (depth i - old i))) := by
    have hh := hall (Fin.snoc depth B) (Fin.snoc old B) hd ho
    have heq :
        ((∑ j, A j * (Fin.snoc depth B : Fin (P.σ.n + 1) → ℝ) j.castSucc) +
          D * (Fin.snoc depth B : Fin (P.σ.n + 1) → ℝ) (Fin.last P.σ.n)) -
        ((∑ j, A j * (Fin.snoc old B : Fin (P.σ.n + 1) → ℝ) j.castSucc) +
          D * (Fin.snoc old B : Fin (P.σ.n + 1) → ℝ) (Fin.last P.σ.n)) =
        ∑ j, A j * (depth j - old j) := by
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [heq] at hh
    apply hh.congr
    intro l
    rw [HP.1, HP.1]
    ring
  have hcoarse : Tendsto (fun l => physicalBlockIncrement g m q.1 q.2 0 (h l) (fun _ => 1))
      atTop (𝓝 (∑ i, A i)) := by
    simpa only [physicalBlockIncrement, sub_zero, mul_one, mul_zero, add_zero] using
      hinc 0 (fun _ => 1) (fun _ => 0)
        (constantBlockDirection_mem_cone P.σ 1) (constantBlockDirection_mem_cone P.σ 0)
  refine ⟨h, hpos, hlim, ?_⟩
  intro B hB hmB
  have hblock (depth : Fin P.σ.n → ℝ) (hd : ∀ i, depth i ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun l => physicalBlockIncrement g m q.1 q.2 B (h l)
        (fun j => depth (P.σ.ι j))) atTop (𝓝 (∑ i, A i * depth i)) := by
    simpa only [physicalBlockIncrement, sub_zero, mul_zero, add_zero] using
      hinc B depth (fun _ => 0) (HP.2 B hB hmB depth hd)
        (HP.2 B hB hmB (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩))
  have hcoord (i : Fin P.σ.n) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun l => physicalBlockIncrement g m q.1 q.2 B (h l)
        (fun j => (Pi.single i α : Fin P.σ.n → ℝ) (P.σ.ι j))) atTop (𝓝 (A i * α)) := by
    have hd (k : Fin P.σ.n) : (Pi.single i α : Fin P.σ.n → ℝ) k ∈ Icc (0 : ℝ) 1 := by
      by_cases hk : k = i
      · simpa only [hk, Pi.single_eq_same] using hα
      · simp [Pi.single_apply, hk, Ne.symm hk]
    simpa [Pi.single_apply] using hblock (Pi.single i α) hd
  have hfull := hblock (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  simp only [mul_one] at hfull
  refine ⟨hcoord, ?_, ?_⟩
  · simpa only [sub_self, abs_zero] using (hcoarse.sub hfull).abs
  · have hs := tendsto_finset_sum univ (fun i _ => hcoord i 1 ⟨zero_le_one, le_rfl⟩)
    simpa only [mul_one, sub_self] using hs.sub hfull

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
