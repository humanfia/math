import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicFloor
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedGeometry
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.Repayment

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace IsotropicSample

/-- Buffer the actual current full sample in each geometric localizer,
then retain its incoming coarse fibers. Neither physical sites nor the
incoming geometric labels are replaced by numerical preparation tags. -/
theorem uniform_buffered_sample {γ β ν : ℝ} (hG : PacketGrowth γ β)
    {B : ClassBounds} (hB : B.Valid) (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : PacketSystem), S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (B' : ClassBounds) (r floorPower Ccut Q E Kenergy : ℝ) (H : ℕ → ℝ)
        (F : Cut.GeometricCutFamily S B B' r 0 floorPower Ccut Q E Kenergy H)
        (n : ℕ) (D : Fin n → Aperture) (Ω P W : Type)
        [Fintype Ω] [Fintype P] [Fintype W]
        (k α h C δ θ R' : ℝ) (s : IsotropicSample S D Ω P W k α h C),
      0 ≤ δ → (s.x.toTest K).deficit γ β ≤ δ → 0 < θ →
      S.ε ^ θ ≤ 1 / 2 → 0 ≤ R' →
      ∀ off : Cut.GeometricIndex S r 0 → Fin 4 → ℝ,
      ∃ (shift : Cut.GeometricIndex S r 0 → Fin 16)
        (s' : IsotropicSample S D Ω P W k (α + θ + Real.log 2 / S.ℓ) h C),
        (s'.x.toTest K).deficit γ β ≤
          4 * (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) ∧
        s'.x.site = s.x.site ∧ s'.x.label = s.x.label ∧
        (∀ ω, 0 < s'.x.probability ω → 0 < s.x.probability ω) ∧
        (∀ ω, 0 < s'.x.probability ω →
          let j := Cut.geometricTag S r 0 (s'.x.site ω)
          Cell.Buffered (F.localSystem j) (F.preparedWidth R' j) (shift j) (off j)
            (Cut.geometricSite S r 0 j (s'.x.site ω))) := by
  classical
  obtain ⟨ε₀, hε₀, hretain⟩ := uniform_retained_event hG hB hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hε K hK B' r floorPower Ccut Q E Kenergy H F n D Ω P W _ _ _
    k α h C δ θ R' s hδ hsat hθ hhalf hR' off
  have hwidth (j : Cut.GeometricIndex S r 0) : 0 < F.preparedWidth R' j := by
    have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos (F.valid j)
    dsimp [Cut.GeometricCutFamily.preparedWidth]
    positivity
  obtain ⟨shift, A, _, hA, hbuf⟩ := F.exists_current_buffered_event s.x
    (F.preparedWidth R') hwidth off
  obtain ⟨good, _, hE, sE, hmassE, hxE, hdefE⟩ := hretain S hS hε K hK n D Ω P W
    k α h C δ θ (1 / 2) s hδ hsat hθ hhalf (by norm_num) A (by linarith)
  let s' := sE.weaken hS.1 hS.2.1.le
    (show k - (α + θ + Real.log 2 / S.ℓ) ≤
      k - (α + θ + Real.log (1 / (1 / 2 : ℝ)) / S.ℓ) by norm_num)
  have hxx : s'.x = s.x.condition (fun ω => A ω ∧ good (s.coarse ω)) hE := hxE
  refine ⟨shift, s', ?_, ?_, ?_, ?_, ?_⟩
  · change (sE.x.toTest K).deficit γ β ≤ _
    have hh : 2 * (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) / (1 / 2) =
        4 * (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) := by ring
    simpa only [hh] using hdefE
  · rw [hxx]
    rfl
  · rw [hxx]
    rfl
  · intro ω hω
    rw [hxx] at hω
    exact (s.x.condition_support _ hE hω).2
  · intro ω hω
    rw [hxx] at hω ⊢
    exact hbuf ω (s.x.condition_support _ hE hω).1.1

end IsotropicSample

end Submission.Obl.br3_critical_packet_forced_root_reduction
