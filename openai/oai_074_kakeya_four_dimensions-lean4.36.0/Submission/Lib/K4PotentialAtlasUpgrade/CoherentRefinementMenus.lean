/- Adapted from: here:o289
   Session x1051, checked commits 45170c911 and b7d45ad82.
   Source: Submission/Obl/k4_profile_adapted_potential_completion/.
   Only the geometric atlas upgrade is exported; no completion theorem is assumed. -/
import Submission.Lib.K4PotentialAtlasUpgrade.CoherentAtlasRefinement
/-! Deep original-packet menus for a genuine refined potential atlas. -/

noncomputable section

namespace Submission.Lib.K4PotentialAtlasUpgrade.CoherentRefinementMenus

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4VelocityStrips
open scoped RealInnerProductSpace

-- Generalized from this tree's accepted
-- Submission/Lib/K4PotentialStripAtlas/Narrowing/StripNearbyMultiplicity.lean,
-- x0945, original o267 commit 83b193ae. The added world guard is necessary:
-- incidence sets from different original worlds need not be disjoint.
open Classical in
theorem world_nearby_multiplicity {ι : Type} [Fintype ι] {W T M D H : ℕ}
    {N κ depth V δ : ℝ} {B : Fin W → ℝ} {E : Fin W → Set Event}
    (d : StripRefinement ι) (p : ι → StripParent W T)
    (hold : ∀ b, (p b).Valid N M D κ depth B E)
    (w : Fin W) (S : Set Event) (parents : Finset ι) (x0 : ι → Fin 3 → ℝ)
    (hr : 0 < d.radius) (hδ : 0 ≤ δ) (hn : ∀ b i, ‖d.normal b i‖ = 1)
    (hknown : ∀ b x, x ∈ (p b).incidences ∩ S → (p b).world = w → b ∈ parents)
    (hbase : ∀ b ∈ parents, ∀ x ∈ (p b).incidences ∩ S,
      ∀ j, |x0 b j - PacketBaseDiameter.baseAt (PlaneTemplateRefinement.nativeFrame (p b)) x.1 x.2 j| ≤ δ)
    (hvel : ∀ b ∈ parents, ∀ x ∈ (p b).incidences ∩ S,
      ‖packetVelocity (((2 : ℝ) ^ T)⁻¹) (p b).frame (p b).velocity x.1‖ ≤ V)
    (hsmall : 2 * δ + δ * (V + (d.normalBudget : ℝ) * d.radius) ≤ (H : ℝ) * d.radius) :
    (Finset.univ.filter (fun b : d.Label =>
      (p b.1).world = w ∧ (d.incidence p b ∩ S).Nonempty)).card ≤
      parents.card * (d.count * (2 * (d.normalBudget + H) + 1)) := by
  apply strip_midpoint_label_count (d.normalBudget + H)
    (fun b : d.Label => b.1) (fun b : d.Label => b.2.1) (fun b : d.Label => (b.2.2 : ℤ))
    ?_ parents (fun _ => d.radius) d.normal d.offset (fun b => x0 b 0)
    (fun b => WithLp.toLp 2 ![x0 b 1, x0 b 2]) _ ?_
  · intro b b' he
    exact Prod.ext (congrArg Sigma.fst he)
      (Prod.ext (congrArg (fun z : Σ _b : ι, Σ _i : Fin d.count, ℤ => z.2.1) he)
        (Subtype.ext (congrArg (fun z : Σ _b : ι, Σ _i : Fin d.count, ℤ => z.2.2) he)))
  · intro b hb
    obtain ⟨hw, x, hx, hxS⟩ := hb
    have hxold : x ∈ (p b.1).incidences ∩ S := ⟨hx.1, hxS⟩
    have hp := hknown b.1 x hxold hw
    refine ⟨hp, ?_⟩
    let v := packetVelocity (((2 : ℝ) ^ T)⁻¹) (p b.1).frame (p b.1).velocity x.1
    let n := d.normal b.1 b.2.1
    let β := d.offset b.1 b.2.1
    have hv : |inner ℝ v n - β| ≤ (d.normalBudget : ℝ) * d.radius := hx.2.1.2.1
    have hβ : |β| ≤ V + (d.normalBudget : ℝ) * d.radius := by
      calc
        _ = |inner ℝ v n - (inner ℝ v n - β)| := by congr 1; ring
        _ ≤ |inner ℝ v n| + |inner ℝ v n - β| := abs_sub _ _
        _ ≤ ‖v‖ * ‖n‖ + (d.normalBudget : ℝ) * d.radius :=
          add_le_add (abs_real_inner_le_norm _ _) hv
        _ ≤ V + (d.normalBudget : ℝ) * d.radius := by
          rw [hn, mul_one]
          exact add_le_add (hvel _ hp x hxold) le_rfl
    have hsmall' : 2 * δ + δ * |β| ≤ (H : ℝ) * d.radius :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hβ hδ)).trans hsmall
    have ht := ((hold b.1).2.2.2.2.2.2.2.2.2.2.1 x hxold.1).2.2.1
    have ht' : x.2 ∈ Icc (p b.1).start ((p b.1).start + ((2 : ℝ) ^ T)⁻¹) := by
      have hend : (p b.1).start + ((2 : ℝ) ^ T)⁻¹ =
          ((p b.1).timeIndex.val + 1 : ℝ) / (2 : ℝ) ^ T := by
        simp only [StripParent.start]
        ring
      rw [hend]
      exact ht
    have hh := PlaneTemplateRefinement.packet_midpoint_bin_known_nearby
      (PlaneTemplateRefinement.nativeFrame (p b.1)) x.1 x.2 (x0 b.1) n β d.radius δ
      d.normalBudget H (by dsimp [PlaneTemplateRefinement.nativeFrame]; positivity)
      hr ht' (hn _ _) hv (hbase _ hp x hxold) hsmall'
    have hbin := hx.2.2
    change ⌊inner ℝ (packetPosition (p b.1).frame (p b.1).center (p b.1).velocity x.1
      ((p b.1).start + ((2 : ℝ) ^ T)⁻¹ / 2)) n / d.radius⌋ = (b.2.2 : ℤ) at hbin
    change ⌊inner ℝ (packetPosition (p b.1).frame (p b.1).center (p b.1).velocity x.1
      ((p b.1).start + ((2 : ℝ) ^ T)⁻¹ / 2)) n / d.radius⌋ ∈ _ at hh
    rwa [hbin] at hh

section Actual

open Quadratic
open PlaneTemplateRefinement (nativeFrame)

variable {W m Mp Dp Mf Df q : ℕ} {p : OriginalPath W}
    {N L κ₁ δ₀ σ gain α e : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Geometry N Mp Dp B E)
    {a : AtlasData p} {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s gain Mf Df q α e H)

def deepBaseRadius (a : AtlasData p) (N L α κfine : ℝ) (b : Fin p.C) : ℝ :=
  (1 + 2 * N ^ α + 4 * N ^ α * κfine ^ 2 /
    N ^ (-(p.nw a.level + a.gain * L + α))) *
      ((((2 : ℝ) ^ p.T (p.lev b))⁻¹) / (((2 : ℝ) ^ p.T a.level)⁻¹))

include hp ha in
/-- The actual fine original packet has a small base diameter in every
current atlas frame. The inverse-frame price is its geometric gain and
profile, independently of all polynomial format exponents. -/
theorem original_packet_base_diameter (hN : 0 < N) (v : Fin a.n) (b : Fin p.C)
    (z z₀ : Incidence) (hz : z ∈ a.counted v ∩ p.counted b)
    (hz₀ : z₀ ∈ a.counted v ∩ p.counted b) (i : Fin 3) :
    |PacketBaseDiameter.baseAt (nativeFrame (CoherentNativeAtlas.parent hp ha v)) z.1 z.2 i -
      PacketBaseDiameter.baseAt (nativeFrame (CoherentNativeAtlas.parent hp ha v)) z₀.1 z₀.2 i| ≤
      deepBaseRadius a N L α p.κ b := by
  let old := CoherentNativeAtlas.parent hp ha v
  let fine := CoherentReferenceCapacity.originalParent hp b
  have hold := CoherentNativeAtlas.parent_valid hp ha v
  have hfine := CoherentReferenceCapacity.originalParent_valid hp b
  have hfour : (4 : ℝ) ^ p.T a.level * (((2 : ℝ) ^ p.T a.level)⁻¹) ^ 2 = 1 := by
    rw [show (4 : ℝ) ^ p.T a.level = ((2 : ℝ) ^ p.T a.level) ^ 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      simp only [← pow_mul]
      congr 1
      omega]
    rw [← mul_pow, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ p.T a.level ≠ 0), one_pow]
  have hdet : N ^ (-(p.nw a.level + a.gain * L + α)) *
      (((2 : ℝ) ^ p.T a.level)⁻¹) ^ 2 ≤ |old.frame.det| := by
    calc
      _ ≤ (|old.frame.det| * (4 : ℝ) ^ p.T a.level) *
          (((2 : ℝ) ^ p.T a.level)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right (ha.2.2.2.2.2.2.2.2.1 v).2.2.2.2.1 (sq_nonneg _)
      _ = _ := by rw [mul_assoc, hfour, mul_one]
  have hfinz := hp.counted_support b z hz.2
  have hfinz₀ := hp.counted_support b z₀ hz₀.2
  have hend : fine.start + ((2 : ℝ) ^ p.T (p.lev b))⁻¹ =
      ((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b) := by
    dsimp [fine, CoherentReferenceCapacity.originalParent, StripParent.start]
    ring
  have ht : z.2 ∈ Icc fine.start (fine.start + ((2 : ℝ) ^ p.T (p.lev b))⁻¹) :=
    ⟨hfinz.2.2.1.1, by rw [hend]; exact hfinz.2.2.1.2⟩
  have hs : z₀.2 ∈ Icc fine.start (fine.start + ((2 : ℝ) ^ p.T (p.lev b))⁻¹) :=
    ⟨hfinz₀.2.2.1.1, by rw [hend]; exact hfinz₀.2.2.1.2⟩
  have holdz₀ : z₀.1 ∈ old.trajectories :=
    (hold.2.2.2.2.2.2.2.2.2.2.1 z₀ hz₀.1).2.1
  have hgeo := ((hfine.2.2.2.2.2.2.2.2.2.1 z.1 hfinz.2.1).2.2 z.2 hfinz.2.2.1).1
  have hgeo₀ := ((hfine.2.2.2.2.2.2.2.2.2.1 z₀.1 hfinz₀.2.1).2.2 z.2 hfinz.2.2.1).1
  have hh := PacketBaseDiameter.native_base_diameter (nativeFrame old) (nativeFrame fine)
    (by dsimp [nativeFrame]; positivity) (by dsimp [nativeFrame]; positivity)
    (Real.rpow_pos_of_pos hN α).le (zero_le_one.trans hp.one_le_slack)
    (Real.rpow_pos_of_pos hN _)
    (by simpa only [nativeFrame, div_eq_mul_inv] using hold.2.2.2.1) hdet
    hfine.1 (by simpa only [nativeFrame, div_eq_mul_inv] using hfine.2.2.2.1)
    z.1 z₀.1 z.2 z₀.2 ht hs
    (CoherentArmSoundness.velocity_bound_of_valid old hold holdz₀) hgeo hgeo₀ i
  exact hh

include hp ha in
theorem exists_original_packet_base_centers (hN : 0 < N) (b : Fin p.C) :
    ∃ x0 : Fin a.n → Fin 3 → ℝ, ∀ v, ∀ z ∈ a.counted v ∩ p.counted b, ∀ i,
      |x0 v i - PacketBaseDiameter.baseAt (nativeFrame (CoherentNativeAtlas.parent hp ha v)) z.1 z.2 i| ≤
        deepBaseRadius a N L α p.κ b := by
  classical
  let z₀ (v : Fin a.n) : Incidence := Classical.epsilon (fun z => z ∈ a.counted v ∩ p.counted b)
  refine ⟨fun v => PacketBaseDiameter.baseAt (nativeFrame (CoherentNativeAtlas.parent hp ha v))
    (z₀ v).1 (z₀ v).2, fun v z hz i => ?_⟩
  have hz₀ : z₀ v ∈ a.counted v ∩ p.counted b := Classical.epsilon_spec ⟨z, hz⟩
  exact original_packet_base_diameter hp ha hN v b (z₀ v) z hz₀ hz i

include hp ha in
open Classical in
/-- Actual original overlaps supply the whole nearby-midpoint menu.
Only its explicit radius inequality remains as a numerical premise. -/
theorem actual_refinement_nearby_count (hN : 0 < N) (d : StripRefinement (Fin a.n))
    (b : Fin p.C) (hdeep : a.deep N L α b) {C₀ : ℕ}
    (hr : 0 < d.radius) (hn : ∀ v j, ‖d.normal v j‖ = 1)
    (hsmall : 2 * deepBaseRadius a N L α p.κ b +
      deepBaseRadius a N L α p.κ b * (2 * N ^ α + (d.normalBudget : ℝ) * d.radius) ≤
        (C₀ : ℝ) * d.radius) :
    (Finset.univ.filter (fun c : d.Label =>
      p.world (a.original c.1) = p.world b ∧
        (d.incidence (CoherentNativeAtlas.parent hp ha) c ∩ p.counted b).Nonempty)).card ≤
      (a.originalMenus N L α b).card * (d.count * (2 * (d.normalBudget + C₀) + 1)) := by
  obtain ⟨x0, hx0⟩ := exists_original_packet_base_centers hp ha hN b
  apply world_nearby_multiplicity d (CoherentNativeAtlas.parent hp ha)
    (CoherentNativeAtlas.parent_valid hp ha) (p.world b) (p.counted b)
    (a.originalMenus N L α b) x0 hr _ hn _ _ _ hsmall
  · unfold deepBaseRadius
    positivity
  · intro v z hz hw
    simp only [AtlasData.originalMenus, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hdeep, hw, z, hz⟩
  · intro v _ z hz j
    exact hx0 v z hz j
  · intro v _ z hz
    have hold := CoherentNativeAtlas.parent_valid hp ha v
    exact CoherentArmSoundness.velocity_bound_of_valid _ hold
      (hold.2.2.2.2.2.2.2.2.2.2.1 z hz.1).2.1

include hp ha in
open Classical in
theorem refinement_world_count_eq (d : StripRefinement (Fin a.n)) (β κ : ℝ) (b : Fin p.C) :
    ({i : Fin (Fintype.card d.Label) |
      p.world ((CoherentAtlasRefinement.refinementAtlas hp ha d β κ).original i) = p.world b ∧
        ((CoherentAtlasRefinement.refinementAtlas hp ha d β κ).counted i ∩ p.counted b).Nonempty}).ncard =
      (Finset.univ.filter (fun c : d.Label =>
        p.world (a.original c.1) = p.world b ∧
          (d.incidence (CoherentNativeAtlas.parent hp ha) c ∩ p.counted b).Nonempty)).card := by
  classical
  dsimp only [CoherentAtlasRefinement.refinementAtlas]
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  simp only [Set.Finite.toFinset_ofPred]
  change (Finset.univ.filter (fun i : Fin (Fintype.card d.Label) =>
    p.world (a.original (CoherentAtlasRefinement.label d i).1) = p.world b ∧
      (d.incidence (CoherentNativeAtlas.parent hp ha) (CoherentAtlasRefinement.label d i) ∩
        p.counted b).Nonempty)).card = _
  simp only [Finset.card_filter]
  exact Fintype.sum_equiv (Fintype.equivFin d.Label).symm _ _ (fun _ => rfl)

include hp ha in
theorem refinement_deep_implies_old_deep (d : StripRefinement (Fin a.n)) (β κ α' : ℝ)
    (hN : 1 ≤ N) (hL : 0 ≤ L) (hβ : a.gain ≤ β) (hα : α ≤ α') (b : Fin p.C)
    (hdeep : (CoherentAtlasRefinement.refinementAtlas hp ha d β κ).deep N L α' b) :
    a.deep N L α b := by
  change a.level < p.lev b ∧
    (2 : ℝ) ^ p.T a.level * N ^ (β * L + |p.nw a.level| + 4 * α') ≤
      (2 : ℝ) ^ p.T (p.lev b) at hdeep
  refine ⟨hdeep.1, ?_⟩
  apply le_trans _ hdeep.2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hN
  nlinarith

include hp ha in
theorem refinement_deep_bound (d : StripRefinement (Fin a.n)) (β α' : ℝ) {C₀ : ℕ}
    (hN : 1 ≤ N) (hL : 0 ≤ L) (hβ : a.gain ≤ β) (hα : α ≤ α')
    (hr : 0 < d.radius) (hn : ∀ v j, ‖d.normal v j‖ = 1)
    (hmult : N ^ α * (d.count * (2 * (d.normalBudget + C₀) + 1) : ℕ) ≤ N ^ α')
    (hsmall : ∀ b : Fin p.C,
      (CoherentAtlasRefinement.refinementAtlas hp ha d β (N ^ α)).deep N L α' b →
      2 * deepBaseRadius a N L α p.κ b +
        deepBaseRadius a N L α p.κ b * (2 * N ^ α + (d.normalBudget : ℝ) * d.radius) ≤
          (C₀ : ℝ) * d.radius) :
    ∀ b : Fin p.C,
      (CoherentAtlasRefinement.refinementAtlas hp ha d β (N ^ α)).deep N L α' b →
      (({i : Fin (Fintype.card d.Label) |
        p.world ((CoherentAtlasRefinement.refinementAtlas hp ha d β (N ^ α)).original i) = p.world b ∧
          ((CoherentAtlasRefinement.refinementAtlas hp ha d β (N ^ α)).counted i ∩
            p.counted b).Nonempty}).ncard : ℝ) ≤ N ^ α' := by
  classical
  intro b hb
  rw [refinement_world_count_eq hp ha]
  have hold := refinement_deep_implies_old_deep hp ha d β (N ^ α) α' hN hL hβ hα b hb
  have hc := actual_refinement_nearby_count hp ha (zero_lt_one.trans_le hN) d b hold
    hr hn (hsmall b hb)
  have hc' : ((Finset.univ.filter (fun c : d.Label =>
      p.world (a.original c.1) = p.world b ∧
        (d.incidence (CoherentNativeAtlas.parent hp ha) c ∩ p.counted b).Nonempty)).card : ℝ) ≤
      ((a.originalMenus N L α b).card : ℝ) *
        (d.count * (2 * (d.normalBudget + C₀) + 1) : ℕ) := by exact_mod_cast hc
  exact hc'.trans ((mul_le_mul_of_nonneg_right
    (ha.originalMenus_card (zero_le_one.trans hN) b) (by positivity)).trans hmult)

end Actual

end Submission.Lib.K4PotentialAtlasUpgrade.CoherentRefinementMenus
