/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/Narrowing/StripNearbyMultiplicity.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.TemplateNearbyMenus
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripMultiplicity

namespace Submission.Lib.K4PotentialStripAtlas.Narrowing.StripRefinement
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory
open Submission.Lib.K4VelocityStrips
open scoped RealInnerProductSpace

noncomputable section

open Classical in
/-- Original fine-packet geometry, a finite actual parent menu, and the
advertised velocity strips control every refined fragment meeting S. -/
theorem nearby_multiplicity {α : Type} [Fintype α] {W T M D H : ℕ}
    {N κ depth V δ : ℝ} {B : Fin W → ℝ} {E : Fin W → Set Event}
    (d : StripRefinement α) (p : α → StripParent W T)
    (hold : ∀ b, (p b).Valid N M D κ depth B E)
    (S : Set Event) (parents : Finset α) (x0 : α → Fin 3 → ℝ)
    (hr : 0 < d.radius) (hδ : 0 ≤ δ) (hn : ∀ b i, ‖d.normal b i‖ = 1)
    (hknown : ∀ b x, x ∈ (p b).incidences ∩ S → b ∈ parents)
    (hbase : ∀ b ∈ parents, ∀ x ∈ (p b).incidences ∩ S,
      ∀ j, |x0 b j - PacketBaseDiameter.baseAt (PlaneTemplateRefinement.nativeFrame (p b)) x.1 x.2 j| ≤ δ)
    (hvel : ∀ b ∈ parents, ∀ x ∈ (p b).incidences ∩ S,
      ‖packetVelocity (((2 : ℝ) ^ T)⁻¹) (p b).frame (p b).velocity x.1‖ ≤ V)
    (hsmall : 2 * δ + δ * (V + (d.normalBudget : ℝ) * d.radius) ≤ (H : ℝ) * d.radius) :
    (Finset.univ.filter (fun a : d.Label => (d.incidence p a ∩ S).Nonempty)).card ≤
      parents.card * (d.count * (2 * (d.normalBudget + H) + 1)) := by
  apply strip_midpoint_label_count (d.normalBudget + H)
    (fun a : d.Label => a.1) (fun a : d.Label => a.2.1) (fun a : d.Label => (a.2.2 : ℤ))
    ?_ parents (fun _ => d.radius) d.normal d.offset (fun b => x0 b 0)
    (fun b => WithLp.toLp 2 ![x0 b 1, x0 b 2]) _ ?_
  · intro a a' he
    exact Prod.ext (congrArg Sigma.fst he)
      (Prod.ext (congrArg (fun z : Σ _b : α, Σ _i : Fin d.count, ℤ => z.2.1) he)
        (Subtype.ext (congrArg (fun z : Σ _b : α, Σ _i : Fin d.count, ℤ => z.2.2) he)))
  · intro a ha
    obtain ⟨x, hx, hxS⟩ := ha
    have hxold : x ∈ (p a.1).incidences ∩ S := ⟨hx.1, hxS⟩
    have hb := hknown a.1 x hxold
    refine ⟨hb, ?_⟩
    let v := packetVelocity (((2 : ℝ) ^ T)⁻¹) (p a.1).frame (p a.1).velocity x.1
    let n := d.normal a.1 a.2.1
    let β := d.offset a.1 a.2.1
    have hv : |inner ℝ v n - β| ≤ (d.normalBudget : ℝ) * d.radius := hx.2.1.2.1
    have hβ : |β| ≤ V + (d.normalBudget : ℝ) * d.radius := by
      calc
        _ = |inner ℝ v n - (inner ℝ v n - β)| := by congr 1; ring
        _ ≤ |inner ℝ v n| + |inner ℝ v n - β| := abs_sub _ _
        _ ≤ ‖v‖ * ‖n‖ + (d.normalBudget : ℝ) * d.radius := add_le_add (abs_real_inner_le_norm _ _) hv
        _ ≤ V + (d.normalBudget : ℝ) * d.radius := by
          rw [hn, mul_one]
          exact add_le_add (hvel _ hb x hxold) le_rfl
    have hsmall' : 2 * δ + δ * |β| ≤ (H : ℝ) * d.radius :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hβ hδ)).trans hsmall
    have ht := ((hold a.1).2.2.2.2.2.2.2.2.2.2.1 x hxold.1).2.2.1
    have ht' : x.2 ∈ Icc (p a.1).start ((p a.1).start + ((2 : ℝ) ^ T)⁻¹) := by
      have hend : (p a.1).start + ((2 : ℝ) ^ T)⁻¹ =
          ((p a.1).timeIndex.val + 1 : ℝ) / (2 : ℝ) ^ T := by
        simp only [StripParent.start]
        ring
      rw [hend]
      exact ht
    have hh := PlaneTemplateRefinement.packet_midpoint_bin_known_nearby
      (PlaneTemplateRefinement.nativeFrame (p a.1)) x.1 x.2 (x0 a.1) n β d.radius δ
      d.normalBudget H (by dsimp [PlaneTemplateRefinement.nativeFrame]; positivity)
      hr ht' (hn _ _) hv (hbase _ hb x hxold) hsmall'
    have hbin := hx.2.2
    change ⌊inner ℝ
      (packetPosition (p a.1).frame (p a.1).center (p a.1).velocity x.1
        ((p a.1).start + ((2 : ℝ) ^ T)⁻¹ / 2)) n / d.radius⌋ = (a.2.2 : ℤ) at hbin
    change ⌊inner ℝ
      (packetPosition (p a.1).frame (p a.1).center (p a.1).velocity x.1
        ((p a.1).start + ((2 : ℝ) ^ T)⁻¹ / 2)) n / d.radius⌋ ∈ _ at hh
    rw [hbin] at hh
    exact hh

end

end Submission.Lib.K4PotentialStripAtlas.Narrowing.StripRefinement
