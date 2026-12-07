/- Adapted from LOT tree oai_074_kakeya_four_dimensions, obligation o229,
   session x0954, commits 8ef0b19c and 43a207d4, file OriginalIndexedWorldCaps.lean.
   Helper namespace and imports renamed for obligation o278. -/
import Submission.Obl.k4_scalar_graph_residual_discovery.OriginalWorldCaps
import Submission.Obl.k4_scalar_graph_residual_discovery.DiscoveryPieces

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_graph_residual_discovery

open Set MeasureTheory Filter
open scoped ENNReal
open Submission.Lib.K4CommonLocalChoice
open Submission.Obl.k4_scalar_grid_parameter_preparation

namespace ScalarData

noncomputable section

/-- The frozen original spatial caps and the finite family of original
prior intersections give the all-real cap certificate. The selector uses
exactly the same indexed mesh levels as the global cuts. Only the later
normalization pays the interpolation factor `N^(1/J)`. -/
theorem prepData.original_indexed_world_caps {D : ScalarData}
    {H : ℕ → ℝ} {θ : (k : ℕ) → Fin (D.W k) → Measure ScalarLine}
    {E₀ : (k : ℕ) → Fin (D.W k) → Set ScalarIncidence}
    (hprep : D.prepData H θ E₀) (hN : ∀ k, 2 ≤ D.N k)
    (J C : ℕ) (hJ : 1 ≤ J) :
    ∀ T : ℝ, 1 < T → ∀ᶠ k in atTop, ∀ (g : Fin (D.W k)) (a : ℝ),
      T⁻¹ ≤ a → a + C + 1 / (D.prepMesh hprep k : ℝ) ≤ T →
      (∃ m : ℕ, a = (m : ℝ) / (D.prepMesh hprep k : ℝ)) →
      let u := fun i : Fin (C * J + 1) =>
        upperGridExponent (D.prepMesh hprep k) (a + (i : ℝ) / J)
      let β := fun i => D.N k ^ (-u i)
      let ρ := D.N k ^ (-a)
      ∀ (R : Set ScalarIncidence), R ⊆ E₀ k g → ∀ (q : Fin 5 → ℤ) (η : ℝ),
      0 < η →
      (D.ρ k g).restrict (E₀ k g) {p | cell ρ p.1.2 = q} ≠ 0 →
      (∀ p ∈ R, ∀ i, (D.ρ k g).restrict (E₀ k g)
        {p' | cell (β i) p'.1.2 = cell (β i) p.1.2} ≠ 0) →
      (∀ p ∈ R, ∀ i, ENNReal.ofReal η * θ k g {l | cell (β i) l.2 = cell (β i) p.1.2} ≤
        θ k g {l | cell ρ l.2 = cell ρ p.1.2 ∧ cell (β i) l.2 = cell (β i) p.1.2}) →
      ∃ caps : Zoom.OriginalWorldCaps (θ k g) R ρ (D.N k ^ (-(C : ℝ))) D.d q,
        caps.H = H k ∧ caps.A = H k * D.N k ^ (1 / (J : ℝ)) ∧ caps.η = η := by
  classical
  intro T hT
  filter_upwards [hprep.original_world_caps hN T hT] with k hk
  intro g a halo hahi hamesh
  dsimp only
  intro R hR q η hη hq hpositive hinter
  let M := D.prepMesh hprep k
  let u := fun i : Fin (C * J + 1) => upperGridExponent M (a + (i : ℝ) / J)
  have hM : 1 ≤ M := ((Classical.choose_spec hprep.2).1 k).1
  have hcost : D.N k ^ (1 / (M : ℝ)) ≤ H k :=
    ((Classical.choose_spec hprep.2).1 k).2
  have hN₁ : 1 < D.N k := by linarith [hN k]
  have ha : 0 ≤ a := (inv_pos.mpr (by linarith : 0 < T)).le.trans halo
  have haT : a ≤ T := by
    have hC : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
    have hMinv : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith
  have hu (i : Fin (C * J + 1)) : T⁻¹ ≤ u i ∧ u i ≤ T := by
    have hh := discovery_prepared_scale hN₁.le ha hM hJ hcost i
    exact ⟨halo.trans hh.1, hh.2.1.trans hahi⟩
  have humesh (i : Fin (C * J + 1)) : ∃ m : ℕ, u i = (m : ℝ) / (M : ℝ) :=
    upperGridExponent_on_grid M (a + (i : ℝ) / J)
  obtain ⟨pick, _, _, hpick⟩ :=
    exists_discovery_piece_selector hN₁ ha M J C hM hJ hcost
  have hζ : 0 < D.N k ^ (-(C : ℝ)) := Real.rpow_pos_of_pos (by linarith [hN k]) _
  have hζ₁ : D.N k ^ (-(C : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN₁.le (neg_nonpos.mpr (Nat.cast_nonneg C))
  have hQ : 1 ≤ D.N k ^ (1 / (J : ℝ)) := Real.one_le_rpow hN₁.le (by positivity)
  have hA : 1 ≤ H k * D.N k ^ (1 / (J : ℝ)) := by
    have hcross := mul_nonneg (sub_nonneg.mpr (hprep.1.1 k)) (sub_nonneg.mpr hQ)
    nlinarith only [hprep.1.1 k, hQ, hcross]
  obtain ⟨caps, hH, hAcap, hηcap, _⟩ :=
    hk g a halo haT hamesh R hR (D.N k ^ (-(C : ℝ)))
      (H k * D.N k ^ (1 / (J : ℝ))) η hζ hζ₁ hA hη
      (fun r => u (pick r))
      (fun r _ _ => ⟨(hu _).1, (hu _).2, humesh _⟩)
      (fun r hr hr₁ => ⟨(hpick r hr hr₁).1, (hpick r hr hr₁).2.1⟩)
      (fun r _ _ p hp => hpositive p hp (pick r))
      (fun r _ _ p hp => hinter p hp (pick r)) q hq
  exact ⟨caps, hH, hAcap, hηcap⟩

end

end ScalarData

end Submission.Obl.k4_scalar_graph_residual_discovery
