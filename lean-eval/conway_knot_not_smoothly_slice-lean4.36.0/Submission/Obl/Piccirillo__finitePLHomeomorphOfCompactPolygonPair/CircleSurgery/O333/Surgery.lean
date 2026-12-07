import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Complexity
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.GlobalTube
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.ImmersionCompact
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.LocalTube
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Planar
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Rounding
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.RoundingModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Transfer
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Tube

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgRound, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:47-65, lib 73afa41051ce.
/-- The conclusions of `TubeFunctions.exists_rounding` used by the surgery: all of them but
`Γ ⊆ interior F` and the signs at the moved points. -/
structure SurgRound (q : Y → E) (u v : Y → ℝ) (ε : ℝ) (F Wa : Set Y) (R : Y → Y) : Prop where
  pos : 0 < ε
  isCompact : IsCompact F
  isOpen : IsOpen Wa
  sub : F ⊆ Wa
  eq_self : ∀ y ∈ Wa, y ∉ interior F → R y = y
  cont : ContinuousOn R (corner u v ∩ Wa)
  inj : InjOn R (corner u v ∩ Wa)
  mapsF : ∀ y ∈ corner u v ∩ F, R y ∈ F
  round : ∀ y ∈ corner u v ∩ Wa, roundG ε (u (R y)) (v (R y)) = 0
  surj : ∀ x ∈ Wa, roundG ε (u x) (v x) = 0 → ∃ y ∈ corner u v ∩ Wa, R y = x
  moved : ∀ y ∈ corner u v ∩ Wa, R y ≠ y → R y ∈ interior F
  chart : ∀ x ∈ Wa, roundG ε (u x) (v x) = 0 →
    ∃ (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen O ∧ x ∈ O ∧ O ⊆ Wa ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ y ∈ O, ((φ (q y)).2 = 0 ↔ roundG ε (u y) (v y) = 0)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgRound.R_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:67-71, lib 73afa41051ce.
theorem SurgRound.R_mem {q : Y → E} {u v : Y → ℝ} {ε : ℝ} {F Wa : Set Y} {R : Y → Y}
    (h : SurgRound q u v ε F Wa R) {y : Y} (hy : y ∈ corner u v ∩ Wa) : R y ∈ Wa := by
  by_cases hR : R y = y
  · rw [hR]; exact hy.2
  · exact h.sub (interior_subset (h.moved y hy hR))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgRound.trivial, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:73-86, lib 73afa41051ce.
/-- The empty rounding, used in the nested case. -/
theorem SurgRound.trivial (q : Y → E) (u v : Y → ℝ) : SurgRound q u v 1 ∅ ∅ id where
  pos := one_pos
  isCompact := isCompact_empty
  isOpen := isOpen_empty
  sub := subset_rfl
  eq_self := fun y hy => absurd hy (notMem_empty y)
  cont := by simp
  inj := by simp
  mapsF := fun y hy => absurd hy.2 (notMem_empty y)
  round := fun y hy => absurd hy.2 (notMem_empty y)
  surj := fun x hx => absurd hx (notMem_empty x)
  moved := fun y hy => absurd hy.2 (notMem_empty y)
  chart := fun x hx => absurd hx (notMem_empty x)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_roundG_zero_pos, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:88-89, lib 73afa41051ce.
theorem surg_roundG_zero_pos {ε a b : ℝ} (hε : 0 < ε) (h : roundG ε a b = 0) : 0 < a + b := by
  unfold roundG at h; linarith [roundedAbs_pos hε (a - b)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_corner_sum, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:91-92, lib 73afa41051ce.
theorem surg_corner_sum {u v : Y → ℝ} {x : Y} (h : x ∈ corner u v) : 0 ≤ u x + v x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_round_chart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:94-135, lib 73afa41051ce.
/-- A chart of the rounded surface gives an immersed chart of a map that is `R ∘ d₀` on the
open set `Ω ∩ d₀ ⁻¹' Wa` of interior points. -/
theorem surg_round_chart {q : Y → E} {ρ : E → ℝ} {e : C(Disk, Y)} {d₀ : Disk → Y}
    (hd₀ : Continuous d₀) {Ω : Set Disk} (hΩ : IsOpen Ω) (hint : ∀ z ∈ Ω, ‖(z : ℂ)‖ < 1)
    {u v : Y → ℝ} {ε : ℝ} {F Wa : Set Y} {R : Y → Y} (hR : SurgRound q u v ε F Wa R)
    (hcorner : ∀ z ∈ Ω, d₀ z ∈ Wa → d₀ z ∈ corner u v)
    (hsurj : ∀ y ∈ corner u v ∩ Wa, ∃ z ∈ Ω, d₀ z = y)
    (hinj : InjOn d₀ (Ω ∩ d₀ ⁻¹' Wa)) (heq : ∀ z ∈ Ω, d₀ z ∈ Wa → e z = R (d₀ z))
    {z : Disk} (hzΩ : z ∈ Ω) (hzWa : d₀ z ∈ Wa) :
    ∃ (U : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen U ∧ z ∈ U ∧ InjOn e U ∧ MapsTo e U O ∧
      IsOpen O ∧ e z ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧
      (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ e '' U ↔ (φ (q x)).2 = 0)) ∧
      (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
        (x ∈ e '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)) := by
  have hc : d₀ z ∈ corner u v ∩ Wa := ⟨hcorner z hzΩ hzWa, hzWa⟩
  have hxeq : e z = R (d₀ z) := heq z hzΩ hzWa
  have hxWa : e z ∈ Wa := hxeq ▸ hR.R_mem hc
  have hxr : roundG ε (u (e z)) (v (e z)) = 0 := hxeq ▸ hR.round _ hc
  obtain ⟨O, φ, hO, hxO, hOWa, hqO, hsrc, hφ, hφs, hφO⟩ := hR.chart (e z) hxWa hxr
  refine ⟨Ω ∩ d₀ ⁻¹' Wa ∩ e ⁻¹' O, O, φ,
    (hΩ.inter (hR.isOpen.preimage hd₀)).inter (hO.preimage e.continuous),
    ⟨⟨hzΩ, hzWa⟩, hxO⟩, ?_, fun a ha => ha.2, hO, hxO, hqO, hsrc, hφ, hφs, ?_, ?_⟩
  · intro a ha b hb hab
    rw [heq a ha.1.1 ha.1.2, heq b hb.1.1 hb.1.2] at hab
    exact hinj ha.1 hb.1 (hR.inj ⟨hcorner a ha.1.1 ha.1.2, ha.1.2⟩
      ⟨hcorner b hb.1.1 hb.1.2, hb.1.2⟩ hab)
  · intro _ x hx
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hφO _ hx, heq a ha.1.1 ha.1.2]
      exact hR.round _ ⟨hcorner a ha.1.1 ha.1.2, ha.1.2⟩
    · intro h0
      obtain ⟨y, hy, hRy⟩ := hR.surj x (hOWa hx) ((hφO x hx).mp h0)
      obtain ⟨a, haΩ, rfl⟩ := hsurj y hy
      have hea : e a = x := by rw [heq a haΩ hy.2, hRy]
      exact ⟨a, ⟨⟨haΩ, hy.2⟩, show e a ∈ O by rw [hea]; exact hx⟩, hea⟩
  · intro h1
    exact absurd h1 (ne_of_lt (hint z hzΩ))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:139-184, lib 73afa41051ce.
/-- Everything the assembly of the new disk uses. `e₀ = d ∘ τ`; near the double circle, on
`Ωp` (resp. `Ωm`), `e₀` lands in the corner of `u, v` (resp. `-u, -v`), which the rounding `R`
(resp. `R'`) replaces by a smooth surface. -/
structure SurgData (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) where
  τ : Disk → Disk
  Ωp : Set Disk
  Ωm : Set Disk
  Good : Set Disk
  Γ : Set Y
  u : Y → ℝ
  v : Y → ℝ
  ε : ℝ
  ε' : ℝ
  F : Set Y
  F' : Set Y
  Wa : Set Y
  Wa' : Set Y
  R : Y → Y
  R' : Y → Y
  cont : Continuous fun z => d (τ z)
  inj : Function.Injective τ
  norm : ∀ z, ‖((τ z : Disk) : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1
  boundary : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → τ z = z
  isOpen_Ωp : IsOpen Ωp
  isOpen_Ωm : IsOpen Ωm
  disj : Disjoint Ωp Ωm
  int_p : ∀ z ∈ Ωp, ‖(z : ℂ)‖ < 1
  int_m : ∀ z ∈ Ωm, ‖(z : ℂ)‖ < 1
  rp : SurgRound q u v ε F Wa R
  rm : SurgRound q (fun x => -u x) (fun x => -v x) ε' F' Wa' R'
  corner_p : ∀ z ∈ Ωp, d (τ z) ∈ Wa ∪ Wa' → d (τ z) ∈ corner u v
  corner_m : ∀ z ∈ Ωm, d (τ z) ∈ Wa ∪ Wa' →
    d (τ z) ∈ corner (fun x => -u x) (fun x => -v x)
  surj_p : ∀ y ∈ corner u v ∩ Wa, ∃ z ∈ Ωp, d (τ z) = y
  surj_m : ∀ y ∈ corner (fun x => -u x) (fun x => -v x) ∩ Wa', ∃ z ∈ Ωm, d (τ z) = y
  injOn_p : InjOn (fun z => d (τ z)) (Ωp ∩ (fun z => d (τ z)) ⁻¹' Wa)
  injOn_m : InjOn (fun z => d (τ z)) (Ωm ∩ (fun z => d (τ z)) ⁻¹' Wa')
  cover : ∀ z, d (τ z) ∈ Wa ∪ Wa' → z ∈ Ωp ∨ z ∈ Ωm
  double : ∀ z w, z ≠ w → d (τ z) = d (τ w) → d (τ z) ∈ Wa ∪ Wa' → d (τ z) ∈ Γ
  Γ_F : Γ ⊆ F
  Γ_F' : ∀ z ∈ Ωm, d (τ z) ∈ Γ → d (τ z) ∈ F'
  good : ∀ N : Set Disk, IsOpen N → N ⊆ Good → IsOpenEmbedding (N.domRestrict τ)
  not_good : ∀ z, z ∉ Good → d (τ z) ∈ Γ ∧ (z ∈ Ωp ∨ z ∈ Ωm)
  level : ∀ y ∈ Wa ∪ Wa', ρ (q y) ≠ 0
  clopen : IsClopen {w : collisionPairs id d | d w.1.1 ∉ Γ ∧ w.1.1 ∈ range τ ∧ w.1.2 ∈ range τ}
  exists_Γ : ∃ w : collisionPairs id d, d w.1.1 ∈ Γ

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
namespace SurgData
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} (D : SurgData q ρ d)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.emap, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:191-194, lib 73afa41051ce.
open Classical in
/-- The new disk: rounded near the double circle, `d ∘ τ` elsewhere. -/
noncomputable def emap (z : Disk) : Y :=
  if z ∈ D.Ωp ∧ d (D.τ z) ∈ D.Wa then D.R (d (D.τ z))
  else if z ∈ D.Ωm ∧ d (D.τ z) ∈ D.Wa' then D.R' (d (D.τ z)) else d (D.τ z)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.far, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:196-199, lib 73afa41051ce.
/-- The far region, where the new disk is `d ∘ τ`. -/
def far : Set Disk :=
  {z | (z ∈ D.Ωp ∧ d (D.τ z) ∉ D.F) ∨ (z ∈ D.Ωm ∧ d (D.τ z) ∉ D.F') ∨
    (d (D.τ z) ∉ D.F ∧ d (D.τ z) ∉ D.F')}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.isOpen_far, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:201-206, lib 73afa41051ce.
theorem isOpen_far : IsOpen D.far := by
  have hF : IsOpen {z : Disk | d (D.τ z) ∉ D.F} :=
    D.rp.isCompact.isClosed.isOpen_compl.preimage D.cont
  have hF' : IsOpen {z : Disk | d (D.τ z) ∉ D.F'} :=
    D.rm.isCompact.isClosed.isOpen_compl.preimage D.cont
  exact ((D.isOpen_Ωp.inter hF).union ((D.isOpen_Ωm.inter hF').union (hF.inter hF')))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.mem_far_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:208-221, lib 73afa41051ce.
theorem mem_far_iff {z : Disk} :
    z ∈ D.far ↔ ¬ (z ∈ D.Ωp ∧ d (D.τ z) ∈ D.F) ∧ ¬ (z ∈ D.Ωm ∧ d (D.τ z) ∈ D.F') := by
  constructor
  · rintro (⟨hp, hF⟩ | ⟨hm, hF'⟩ | ⟨hF, hF'⟩)
    · exact ⟨fun h => hF h.2, fun h => disjoint_left.mp D.disj hp h.1⟩
    · exact ⟨fun h => disjoint_left.mp D.disj h.1 hm, fun h => hF' h.2⟩
    · exact ⟨fun h => hF h.2, fun h => hF' h.2⟩
  · rintro ⟨h1, h2⟩
    by_cases hp : z ∈ D.Ωp
    · exact Or.inl ⟨hp, fun h => h1 ⟨hp, h⟩⟩
    by_cases hm : z ∈ D.Ωm
    · exact Or.inr (Or.inl ⟨hm, fun h => h2 ⟨hm, h⟩⟩)
    have hW : d (D.τ z) ∉ D.Wa ∪ D.Wa' := fun h => (D.cover z h).elim hp hm
    exact Or.inr (Or.inr ⟨fun h => hW (Or.inl (D.rp.sub h)), fun h => hW (Or.inr (D.rm.sub h))⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.cover_near_far, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:223-229, lib 73afa41051ce.
theorem cover_near_far (z : Disk) :
    (z ∈ D.Ωp ∧ d (D.τ z) ∈ D.F) ∨ (z ∈ D.Ωm ∧ d (D.τ z) ∈ D.F') ∨ z ∈ D.far := by
  by_cases h1 : z ∈ D.Ωp ∧ d (D.τ z) ∈ D.F
  · exact Or.inl h1
  by_cases h2 : z ∈ D.Ωm ∧ d (D.τ z) ∈ D.F'
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (D.mem_far_iff.mpr ⟨h1, h2⟩))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.emap_of_p, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:231-234, lib 73afa41051ce.
theorem emap_of_p {z : Disk} (hp : z ∈ D.Ωp) (hW : d (D.τ z) ∈ D.Wa) :
    D.emap z = D.R (d (D.τ z)) := by
  unfold emap
  rw [ite_eq_left ⟨hp, hW⟩]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.emap_of_m, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:236-240, lib 73afa41051ce.
theorem emap_of_m {z : Disk} (hm : z ∈ D.Ωm) (hW : d (D.τ z) ∈ D.Wa') :
    D.emap z = D.R' (d (D.τ z)) := by
  have : ¬ (z ∈ D.Ωp ∧ d (D.τ z) ∈ D.Wa) := fun h => disjoint_left.mp D.disj h.1 hm
  unfold emap
  rw [ite_eq_right this, ite_eq_left ⟨hm, hW⟩]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.emap_of_far, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:242-248, lib 73afa41051ce.
theorem emap_of_far {z : Disk} (hz : z ∈ D.far) : D.emap z = d (D.τ z) := by
  obtain ⟨h1, h2⟩ := D.mem_far_iff.mp hz
  unfold emap
  split_ifs with ha hb
  · exact D.rp.eq_self _ ha.2 (fun h => h1 ⟨ha.1, interior_subset h⟩)
  · exact D.rm.eq_self _ hb.2 (fun h => h2 ⟨hb.1, interior_subset h⟩)
  · rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.continuous_emap, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:250-269, lib 73afa41051ce.
theorem continuous_emap : Continuous D.emap := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rcases D.cover_near_far z with ⟨hp, hF⟩ | ⟨hm, hF'⟩ | h
  · have hG : IsOpen (D.Ωp ∩ (fun z => d (D.τ z)) ⁻¹' D.Wa) :=
      D.isOpen_Ωp.inter (D.rp.isOpen.preimage D.cont)
    have hc : ContinuousOn (fun z => D.R (d (D.τ z))) (D.Ωp ∩ (fun z => d (D.τ z)) ⁻¹' D.Wa) :=
      D.rp.cont.comp D.cont.continuousOn
        (fun z hz => ⟨D.corner_p z hz.1 (Or.inl hz.2), hz.2⟩)
    exact (hc.congr fun z hz => D.emap_of_p hz.1 hz.2).continuousAt
      (hG.mem_nhds ⟨hp, D.rp.sub hF⟩)
  · have hG : IsOpen (D.Ωm ∩ (fun z => d (D.τ z)) ⁻¹' D.Wa') :=
      D.isOpen_Ωm.inter (D.rm.isOpen.preimage D.cont)
    have hc : ContinuousOn (fun z => D.R' (d (D.τ z)))
        (D.Ωm ∩ (fun z => d (D.τ z)) ⁻¹' D.Wa') :=
      D.rm.cont.comp D.cont.continuousOn
        (fun z hz => ⟨D.corner_m z hz.1 (Or.inr hz.2), hz.2⟩)
    exact (hc.congr fun z hz => D.emap_of_m hz.1 hz.2).continuousAt
      (hG.mem_nhds ⟨hm, D.rm.sub hF'⟩)
  · exact (D.cont.continuousOn.congr fun z hz => D.emap_of_far hz).continuousAt
      (D.isOpen_far.mem_nhds h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.e, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:271-272, lib 73afa41051ce.
/-- The new disk. -/
noncomputable def e : C(Disk, Y) := ⟨D.emap, D.continuous_emap⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.e_apply, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:274-274, lib 73afa41051ce.
theorem e_apply (z : Disk) : D.e z = D.emap z := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.near_p_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:276-281, lib 73afa41051ce.
theorem near_p_mem {z : Disk} (hp : z ∈ D.Ωp) (hF : d (D.τ z) ∈ D.F) :
    D.emap z ∈ D.F ∧ roundG D.ε (D.u (D.emap z)) (D.v (D.emap z)) = 0 := by
  have hW := D.rp.sub hF
  have hc : d (D.τ z) ∈ corner D.u D.v := D.corner_p z hp (Or.inl hW)
  rw [D.emap_of_p hp hW]
  exact ⟨D.rp.mapsF _ ⟨hc, hF⟩, D.rp.round _ ⟨hc, hW⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.near_m_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:283-288, lib 73afa41051ce.
theorem near_m_mem {z : Disk} (hm : z ∈ D.Ωm) (hF : d (D.τ z) ∈ D.F') :
    D.emap z ∈ D.F' ∧ roundG D.ε' (-D.u (D.emap z)) (-D.v (D.emap z)) = 0 := by
  have hW := D.rm.sub hF
  have hc := D.corner_m z hm (Or.inr hW)
  rw [D.emap_of_m hm hW]
  exact ⟨D.rm.mapsF _ ⟨hc, hF⟩, D.rm.round _ ⟨hc, hW⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.far_not_Γ, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:290-294, lib 73afa41051ce.
theorem far_not_Γ {z : Disk} (hz : z ∈ D.far) : d (D.τ z) ∉ D.Γ := by
  rcases hz with ⟨_, hF⟩ | ⟨hm, hF'⟩ | ⟨hF, _⟩
  · exact fun h => hF (D.Γ_F h)
  · exact fun h => hF' (D.Γ_F' z hm h)
  · exact fun h => hF (D.Γ_F h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.far_sub_good, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:296-299, lib 73afa41051ce.
theorem far_sub_good : D.far ⊆ D.Good := by
  intro z hz
  by_contra h
  exact D.far_not_Γ hz (D.not_good z h).1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.far_mem_F, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:301-307, lib 73afa41051ce.
theorem far_mem_F {z : Disk} (hz : z ∈ D.far) (hF : d (D.τ z) ∈ D.F) :
    D.u (d (D.τ z)) + D.v (d (D.τ z)) ≤ 0 := by
  rcases hz with ⟨_, hF1⟩ | ⟨hm, _⟩ | ⟨hF1, _⟩
  · exact absurd hF hF1
  · have := surg_corner_sum (D.corner_m z hm (Or.inl (D.rp.sub hF)))
    linarith
  · exact absurd hF hF1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.far_mem_F', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:309-314, lib 73afa41051ce.
theorem far_mem_F' {z : Disk} (hz : z ∈ D.far) (hF : d (D.τ z) ∈ D.F') :
    0 ≤ D.u (d (D.τ z)) + D.v (d (D.τ z)) := by
  rcases hz with ⟨hp, _⟩ | ⟨_, hF1⟩ | ⟨_, hF1⟩
  · exact surg_corner_sum (D.corner_p z hp (Or.inr (D.rm.sub hF)))
  · exact absurd hF hF1
  · exact absurd hF hF1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.near_p_unique, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:316-333, lib 73afa41051ce.
theorem near_p_unique {z w : Disk} (hp : z ∈ D.Ωp) (hF : d (D.τ z) ∈ D.F)
    (hw : D.emap w = D.emap z) : w = z := by
  obtain ⟨hzF, hzr⟩ := D.near_p_mem hp hF
  have hpos := surg_roundG_zero_pos D.rp.pos hzr
  rcases D.cover_near_far w with ⟨hwp, hwF⟩ | ⟨hwm, hwF'⟩ | hwfar
  · have hzW := D.rp.sub hF
    have hwW := D.rp.sub hwF
    rw [D.emap_of_p hp hzW, D.emap_of_p hwp hwW] at hw
    exact D.injOn_p ⟨hwp, hwW⟩ ⟨hp, hzW⟩ (D.rp.inj ⟨D.corner_p w hwp (Or.inl hwW), hwW⟩
      ⟨D.corner_p z hp (Or.inl hzW), hzW⟩ hw)
  · have := surg_roundG_zero_pos D.rm.pos (D.near_m_mem hwm hwF').2
    rw [hw] at this
    linarith
  · have h1 := D.emap_of_far hwfar
    rw [hw] at h1
    have h2 := D.far_mem_F hwfar (h1 ▸ hzF)
    rw [← h1] at h2
    linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.near_m_unique, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:335-352, lib 73afa41051ce.
theorem near_m_unique {z w : Disk} (hm : z ∈ D.Ωm) (hF : d (D.τ z) ∈ D.F')
    (hw : D.emap w = D.emap z) : w = z := by
  obtain ⟨hzF, hzr⟩ := D.near_m_mem hm hF
  have hneg := surg_roundG_zero_pos D.rm.pos hzr
  rcases D.cover_near_far w with ⟨hwp, hwF⟩ | ⟨hwm, hwF'⟩ | hwfar
  · have := surg_roundG_zero_pos D.rp.pos (D.near_p_mem hwp hwF).2
    rw [hw] at this
    linarith
  · have hzW := D.rm.sub hF
    have hwW := D.rm.sub hwF'
    rw [D.emap_of_m hm hzW, D.emap_of_m hwm hwW] at hw
    exact D.injOn_m ⟨hwm, hwW⟩ ⟨hm, hzW⟩ (D.rm.inj ⟨D.corner_m w hwm (Or.inr hwW), hwW⟩
      ⟨D.corner_m z hm (Or.inr hzW), hzW⟩ hw)
  · have h1 := D.emap_of_far hwfar
    rw [hw] at h1
    have h2 := D.far_mem_F' hwfar (h1 ▸ hzF)
    rw [← h1] at h2
    linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.eq_cases, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:354-362, lib 73afa41051ce.
theorem eq_cases {z w : Disk} (h : D.emap z = D.emap w) :
    z = w ∨ (z ∈ D.far ∧ w ∈ D.far) := by
  rcases D.cover_near_far z with ⟨hp, hF⟩ | ⟨hm, hF'⟩ | hz
  · exact Or.inl (D.near_p_unique hp hF h.symm).symm
  · exact Or.inl (D.near_m_unique hm hF' h.symm).symm
  rcases D.cover_near_far w with ⟨hp, hF⟩ | ⟨hm, hF'⟩ | hw
  · exact Or.inl (D.near_p_unique hp hF h)
  · exact Or.inl (D.near_m_unique hm hF' h)
  · exact Or.inr ⟨hz, hw⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.atMostDouble, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:364-376, lib 73afa41051ce.
theorem atMostDouble (hd : GoodImmersion q ρ d) : AtMostDouble D.e := by
  intro z w x hzw hzx
  rw [e_apply, e_apply] at hzw hzx
  rcases D.eq_cases hzw with h | ⟨hz, hw⟩
  · exact Or.inl h
  rcases D.eq_cases hzx with h | ⟨_, hx⟩
  · exact Or.inr (Or.inl h)
  rw [D.emap_of_far hz, D.emap_of_far hw] at hzw
  rw [D.emap_of_far hz, D.emap_of_far hx] at hzx
  rcases hd.1 _ _ _ hzw hzx with h | h | h
  · exact Or.inl (D.inj h)
  · exact Or.inr (Or.inl (D.inj h))
  · exact Or.inr (Or.inr (D.inj h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.level_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:378-392, lib 73afa41051ce.
theorem level_iff (hd : GoodImmersion q ρ d) (z : Disk) :
    ρ (q (D.e z)) = 0 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [e_apply]
  rcases D.cover_near_far z with ⟨hp, hF⟩ | ⟨hm, hF'⟩ | h
  · have hW := D.rp.sub hF
    have hmem : D.emap z ∈ D.Wa := by
      rw [D.emap_of_p hp hW]; exact D.rp.R_mem ⟨D.corner_p z hp (Or.inl hW), hW⟩
    have hint := D.int_p z hp
    exact ⟨fun h0 => absurd h0 (D.level _ (Or.inl hmem)), fun h1 => by linarith⟩
  · have hW := D.rm.sub hF'
    have hmem : D.emap z ∈ D.Wa' := by
      rw [D.emap_of_m hm hW]; exact D.rm.R_mem ⟨D.corner_m z hm (Or.inr hW), hW⟩
    have hint := D.int_m z hm
    exact ⟨fun h0 => absurd h0 (D.level _ (Or.inr hmem)), fun h1 => by linarith⟩
  · rw [D.emap_of_far h, hd.2.1 (D.τ z), D.norm z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.emap_boundary, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:394-398, lib 73afa41051ce.
theorem emap_boundary {z : Disk} (hz : ‖(z : ℂ)‖ = 1) : D.emap z = d z := by
  have hp : z ∉ D.Ωp := fun h => by linarith [D.int_p z h]
  have hm : z ∉ D.Ωm := fun h => by linarith [D.int_m z h]
  unfold emap
  rw [ite_eq_right (fun h => hp h.1), ite_eq_right (fun h => hm h.1), D.boundary z hz]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.essential, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:400-403, lib 73afa41051ce.
/-- The boundary parametrization is unchanged by this interior surgery. -/
theorem simpleRim (h : SimpleRim q d) : SimpleRim q D.e := by
  intro z hz w hw eq
  apply h hz hw
  change q (D.e z) = q (D.e w) at eq
  change q (d z) = q (d w)
  simpa only [e_apply,D.emap_boundary hz,D.emap_boundary hw] using eq

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.immersedCharts, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:405-422, lib 73afa41051ce.
theorem immersedCharts (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) : ImmersedCharts q ρ D.e := by
  intro z
  by_cases hp : z ∈ D.Ωp ∧ d (D.τ z) ∈ D.Wa
  · exact surg_round_chart D.cont D.isOpen_Ωp D.int_p D.rp
      (fun z hz hw => D.corner_p z hz (Or.inl hw)) D.surj_p D.injOn_p
      (fun z hz hw => D.emap_of_p hz hw) hp.1 hp.2
  by_cases hm : z ∈ D.Ωm ∧ d (D.τ z) ∈ D.Wa'
  · exact surg_round_chart D.cont D.isOpen_Ωm D.int_m D.rm
      (fun z hz hw => D.corner_m z hz (Or.inr hw)) D.surj_m D.injOn_m
      (fun z hz hw => D.emap_of_m hz hw) hm.1 hm.2
  have hfar : z ∈ D.far := D.mem_far_iff.mpr
    ⟨fun h => hp ⟨h.1, D.rp.sub h.2⟩, fun h => hm ⟨h.1, D.rm.sub h.2⟩⟩
  obtain ⟨U, O, φ, hU, hzU, -, hinj, hmaps, hO, -, hzO, hqO, hsrc, hφ, hφs, hint, hbd⟩ :=
    immersedChart_of_reparam (e := D.e) hq hd hn D.isOpen_far hfar
      (D.good _ D.isOpen_far D.far_sub_good) (fun y hy => D.emap_of_far hy) (D.norm z)
      isOpen_univ (mem_univ _)
  exact ⟨U, O, φ, hU, hzU, hinj, hmaps, hO, hzO, hqO, hsrc, hφ, hφs, hint, hbd⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.normalCrossings, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:424-446, lib 73afa41051ce.
theorem normalCrossings (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) : NormalCrossings q ρ D.e := by
  intro z w hzw hezw
  rcases D.eq_cases hezw with h | ⟨hz, hw⟩
  · exact absurd h hzw
  have hO₀ : IsOpen (D.F ∪ D.F')ᶜ :=
    (D.rp.isCompact.isClosed.union D.rm.isCompact.isClosed).isOpen_compl
  have hzO₀ : D.e z ∈ (D.F ∪ D.F')ᶜ := by
    rw [e_apply, D.emap_of_far hz]
    intro hmem
    have hW : d (D.τ z) ∈ D.Wa ∪ D.Wa' := hmem.imp (fun h => D.rp.sub h) (fun h => D.rm.sub h)
    have heq : d (D.τ z) = d (D.τ w) := by
      rw [← D.emap_of_far hz, ← D.emap_of_far hw]; exact hezw
    exact D.far_not_Γ hz (D.double z w hzw heq hW)
  have hsub : D.e ⁻¹' (D.F ∪ D.F')ᶜ ⊆ D.far := by
    intro y hy
    rcases D.cover_near_far y with ⟨hp, hF⟩ | ⟨hm, hF'⟩ | h
    · exact absurd (Or.inl (D.near_p_mem hp hF).1) hy
    · exact absurd (Or.inr (D.near_m_mem hm hF').1) hy
    · exact h
  exact normalChart_of_reparam hq hd hn hzw hezw D.isOpen_far hz hw
    (D.good _ D.isOpen_far D.far_sub_good) D.inj (fun y hy => D.emap_of_far hy) (D.norm z)
    hO₀ hzO₀ hsub

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.T, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:448-450, lib 73afa41051ce.
/-- The part of the old double locus that survives. -/
def T : Set (collisionPairs id d) :=
  {w | d w.1.1 ∉ D.Γ ∧ w.1.1 ∈ range D.τ ∧ w.1.2 ∈ range D.τ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.double_far, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:452-454, lib 73afa41051ce.
theorem double_far {zw : Disk × Disk} (h : zw ∈ collisionPairs id D.e) :
    zw.1 ∈ D.far ∧ zw.2 ∈ D.far :=
  (D.eq_cases h.2).resolve_left h.1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.far_of_double, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:456-461, lib 73afa41051ce.
theorem far_of_double {z w : Disk} (hzw : z ≠ w) (heq : d (D.τ z) = d (D.τ w))
    (hΓ : d (D.τ z) ∉ D.Γ) : z ∈ D.far := by
  rcases D.cover_near_far z with ⟨_, hF⟩ | ⟨_, hF'⟩ | h
  · exact absurd (D.double z w hzw heq (Or.inl (D.rp.sub hF))) hΓ
  · exact absurd (D.double z w hzw heq (Or.inr (D.rm.sub hF'))) hΓ
  · exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.continuousAt_τ, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:463-465, lib 73afa41051ce.
theorem continuousAt_τ {z : Disk} (hz : z ∈ D.far) : ContinuousAt D.τ z :=
  (continuousOn_iff_continuous_domRestrict.mpr
    (D.good _ D.isOpen_far D.far_sub_good).continuous).continuousAt (D.isOpen_far.mem_nhds hz)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.toT_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:467-473, lib 73afa41051ce.
theorem toT_mem (zw : collisionPairs id D.e) :
    ((D.τ zw.1.1, D.τ zw.1.2) : Disk × Disk) ∈ collisionPairs id d := by
  have hfar := D.double_far zw.2
  refine ⟨fun h => zw.2.1 (D.inj h), ?_⟩
  show d (D.τ zw.1.1) = d (D.τ zw.1.2)
  rw [← D.emap_of_far hfar.1, ← D.emap_of_far hfar.2]
  exact zw.2.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.toT_memT, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:475-477, lib 73afa41051ce.
theorem toT_memT (zw : collisionPairs id D.e) :
    (⟨_, D.toT_mem zw⟩ : collisionPairs id d) ∈ D.T :=
  ⟨D.far_not_Γ (D.double_far zw.2).1, mem_range_self _, mem_range_self _⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.toT, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:479-481, lib 73afa41051ce.
/-- `(z, w) ↦ (τ z, τ w)` on the new double locus. -/
def toT (zw : collisionPairs id D.e) : D.T :=
  ⟨⟨(D.τ zw.1.1, D.τ zw.1.2), D.toT_mem zw⟩, D.toT_memT zw⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.toT_injective, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:483-490, lib 73afa41051ce.
theorem toT_injective : Function.Injective D.toT := by
  intro a b h
  have h1 : ((D.τ a.1.1, D.τ a.1.2) : Disk × Disk) = (D.τ b.1.1, D.τ b.1.2) :=
    congrArg (fun t : D.T => (t : collisionPairs id d).1) h
  apply Subtype.ext
  apply Prod.ext
  · exact D.inj (congrArg Prod.fst h1)
  · exact D.inj (congrArg Prod.snd h1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.toT_surjective, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:492-503, lib 73afa41051ce.
theorem toT_surjective : Function.Surjective D.toT := by
  rintro ⟨⟨ab, hab, hdab⟩, hΓ, ⟨z, hz⟩, ⟨w, hw⟩⟩
  have hdzw : d (D.τ z) = d (D.τ w) := by rw [hz, hw]; exact hdab
  have hzw : z ≠ w := fun h => hab (by rw [← hz, ← hw, h])
  have hΓz : d (D.τ z) ∉ D.Γ := by rw [hz]; exact hΓ
  have hzf := D.far_of_double hzw hdzw hΓz
  have hwf := D.far_of_double hzw.symm hdzw.symm (hdzw ▸ hΓz)
  refine ⟨⟨(z, w), hzw, ?_⟩, ?_⟩
  · show D.emap z = D.emap w
    rw [D.emap_of_far hzf, D.emap_of_far hwf]; exact hdzw
  · apply Subtype.ext; apply Subtype.ext
    exact Prod.ext hz hw

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.continuous_toT, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:505-516, lib 73afa41051ce.
theorem continuous_toT : Continuous D.toT := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · refine continuous_iff_continuousAt.mpr fun zw => ?_
    exact ContinuousAt.comp (f := fun zw : collisionPairs id D.e => zw.1.1)
      (D.continuousAt_τ (D.double_far zw.2).1)
      (continuous_fst.comp continuous_subtype_val).continuousAt
  · refine continuous_iff_continuousAt.mpr fun zw => ?_
    exact ContinuousAt.comp (f := fun zw : collisionPairs id D.e => zw.1.2)
      (D.continuousAt_τ (D.double_far zw.2).2)
      (continuous_snd.comp continuous_subtype_val).continuousAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.diagramComplexity_lt, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:518-531, lib 73afa41051ce.
theorem diagramComplexity_lt (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) : diagramComplexity D.e < diagramComplexity d := by
  have := hn.finite_components hq hd
  have hIC := D.immersedCharts hq hd hn
  have : CompactSpace (collisionPairs id D.e) :=
    isCompact_iff_compactSpace.mp hIC.isCompact_collisionPairs
  have hne : D.T ≠ univ := by
    obtain ⟨w, hw⟩ := D.exists_Γ
    intro h
    have : w ∈ D.T := h ▸ mem_univ w
    exact this.1 hw
  exact diagramComplexity_lt_of_clopen_model D.clopen hne
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective D.toT ⟨D.toT_injective, D.toT_surjective⟩) D.continuous_toT)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgData.exists_good, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:534-540, lib 73afa41051ce.
include D in
/-- The assembly: the surgery data give the required new disk. -/
theorem exists_good (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) :
    ∃ e : C(Disk, Y), GoodImmersion q ρ e ∧ NormalCrossings q ρ e ∧
      diagramComplexity e < diagramComplexity d :=
  ⟨D.e, ⟨D.atMostDouble hd, D.level_iff hd, D.immersedCharts hq hd hn⟩,
    D.normalCrossings hq hd hn, D.diagramComplexity_lt hq hd hn⟩

end SurgData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
section Plan
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_mem_Γ_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:551-565, lib 73afa41051ce.
theorem surg_mem_Γ_iff (S : CirclePlan d) (a : Disk) :
    d a ∈ d '' S.C ↔ a ∈ S.C ∨ a ∈ S.C' := by
  constructor
  · rintro ⟨c, hc, hca⟩
    by_cases h : a = c
    · exact Or.inl (h ▸ hc)
    · obtain ⟨v, hv, hvw⟩ := S.mem_K_of_fst c a (Ne.symm h) hca hc
      right
      rw [S.C'_eq]
      exact ⟨v, hv, congrArg Prod.snd hvw⟩
  · rintro (h | h)
    · exact ⟨a, h, rfl⟩
    · rw [S.C'_eq] at h
      obtain ⟨v, hv, rfl⟩ := h
      exact ⟨v.1.1, by rw [S.C_eq]; exact ⟨v, hv, rfl⟩, v.2.2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_Γ_sub_C', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:567-571, lib 73afa41051ce.
theorem surg_Γ_sub_C' (S : CirclePlan d) : d '' S.C ⊆ d '' S.C' := by
  rintro _ ⟨c, hc, rfl⟩
  rw [S.C_eq] at hc
  obtain ⟨v, hv, rfl⟩ := hc
  exact ⟨v.1.2, by rw [S.C'_eq]; exact ⟨v, hv, rfl⟩, v.2.2.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_C'_Q, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:573-584, lib 73afa41051ce.
theorem surg_C'_Q (S : CirclePlan d) : S.C' ⊆ S.Q := by
  intro z hz
  rcases S.cover z with h | h | h
  · exfalso
    by_cases hn : S.nested
    · exact disjoint_left.mp S.disjoint_P'_C' (S.case_nested hn (Or.inr h)) hz
    · exact disjoint_left.mp (S.case_disjoint hn) (Or.inr h) (Or.inl hz)
  · exfalso
    by_cases hn : S.nested
    · exact disjoint_left.mp S.disjoint_P'_C' (S.case_nested hn (Or.inl h)) hz
    · exact disjoint_left.mp (S.case_disjoint hn) (Or.inl h) (Or.inl hz)
  · exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_C_Q', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:586-592, lib 73afa41051ce.
theorem surg_C_Q' (S : CirclePlan d) (hn : ¬ S.nested) : S.C ⊆ S.Q' := by
  intro z hz
  have h0 := disjoint_left.mp (S.case_disjoint hn) (Or.inl hz)
  rcases S.cover' z with h | h | h
  · exact absurd (Or.inr h) h0
  · exact absurd (Or.inl h) h0
  · exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_norm, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:594-616, lib 73afa41051ce.
theorem surg_norm (S : CirclePlan d) (z : Disk) :
    ‖((S.τ z : Disk) : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  by_cases h : z ∈ S.P' ∪ S.C'
  · have h1 := S.P'C'_int z h
    have h2 := S.PC_int _ (S.τ_P'C' z h)
    constructor <;> intro h3 <;> linarith
  · have hQ' : z ∈ S.Q' := by
      rcases S.cover' z with h' | h' | h'
      · exact absurd (Or.inl h') h
      · exact absurd (Or.inr h') h
      · exact h'
    by_cases hQ : z ∈ S.Q
    · rw [S.τ_eq_self z hQ hQ']
    · have hPC : z ∈ S.P ∪ S.C := by
        rcases S.cover z with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact absurd h' hQ
      by_cases hn : S.nested
      · exact absurd (S.case_nested hn hPC.symm) (fun h' => h (Or.inl h'))
      · have h1 := S.PC_int z hPC
        have h2 := S.P'C'_int _ (S.τ_PC hn z hPC)
        constructor <;> intro h3 <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_boundary, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:618-629, lib 73afa41051ce.
theorem surg_boundary (S : CirclePlan d) {z : Disk} (hz : ‖(z : ℂ)‖ = 1) : S.τ z = z := by
  have hQ : z ∈ S.Q := by
    rcases S.cover z with h | h | h
    · exact absurd hz (S.PC_int z (Or.inl h)).ne
    · exact absurd hz (S.PC_int z (Or.inr h)).ne
    · exact h
  have hQ' : z ∈ S.Q' := by
    rcases S.cover' z with h | h | h
    · exact absurd hz (S.P'C'_int z (Or.inl h)).ne
    · exact absurd hz (S.P'C'_int z (Or.inr h)).ne
    · exact h
  exact S.τ_eq_self z hQ hQ'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_τ_continuousAt, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:631-648, lib 73afa41051ce.
theorem surg_τ_continuousAt (S : CirclePlan d) {z : Disk} (hC' : z ∉ S.C')
    (hC : ¬ S.nested → z ∉ S.C) : ContinuousAt S.τ z := by
  by_cases hP' : z ∈ S.P'
  · exact (S.continuousOn_τ_P'C'.mono subset_union_left).continuousAt
      (S.isOpen_P'.mem_nhds hP')
  have hQ' : z ∈ S.Q' := ((S.cover' z).resolve_left hP').resolve_left hC'
  by_cases hn : S.nested
  · have : S.τ =ᶠ[𝓝 z] id := Filter.eventually_of_mem (S.isOpen_Q'.mem_nhds hQ')
      (fun y hy => S.τ_nested_Q' hn y hy)
    exact continuousAt_id.congr this.symm
  by_cases hP : z ∈ S.P
  · exact ((S.continuousOn_τ_PC hn).mono subset_union_left).continuousAt
      (S.isOpen_P.mem_nhds hP)
  have hQ : z ∈ S.Q := ((S.cover z).resolve_left hP).resolve_left (hC hn)
  have : S.τ =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem ((S.isOpen_Q.inter S.isOpen_Q').mem_nhds ⟨hQ, hQ'⟩)
      (fun y hy => S.τ_eq_self y hy.1 hy.2)
  exact continuousAt_id.congr this.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_image_homeo, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:650-660, lib 73afa41051ce.
theorem surg_image_homeo {τ : Disk → Disk} {X X' : Set Disk} (hX' : IsOpen X') (h : X ≃ₜ X')
    (hh : ∀ z : X, τ z = h z) {V : Set Disk} (hV : IsOpen V) : IsOpen (τ '' (V ∩ X)) := by
  have : τ '' (V ∩ X) = Subtype.val '' (h '' (Subtype.val ⁻¹' V)) := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzV, hzX⟩, rfl⟩
      exact ⟨h ⟨z, hzX⟩, ⟨⟨z, hzX⟩, hzV, rfl⟩, (hh ⟨z, hzX⟩).symm⟩
    · rintro ⟨_, ⟨z, hzV, rfl⟩, rfl⟩
      exact ⟨z, ⟨hzV, z.2⟩, hh z⟩
  rw [this]
  exact hX'.isOpenMap_subtype_val _ (h.isOpenMap _ (hV.preimage continuous_subtype_val))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_τ_image_open, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:662-686, lib 73afa41051ce.
theorem surg_τ_image_open (S : CirclePlan d) {V : Set Disk} (hV : IsOpen V)
    (hVG : ∀ z ∈ V, z ∉ S.C' ∧ (¬ S.nested → z ∉ S.C)) : IsOpen (S.τ '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzV, rfl⟩
  obtain ⟨hC', hC⟩ := hVG z hzV
  by_cases hP' : z ∈ S.P'
  · obtain ⟨h, hh⟩ := S.τ_homeo_P'
    exact Filter.mem_of_superset
      ((surg_image_homeo S.isOpen_P h hh hV).mem_nhds ⟨z, ⟨hzV, hP'⟩, rfl⟩)
      (image_mono inter_subset_left)
  have hQ' : z ∈ S.Q' := ((S.cover' z).resolve_left hP').resolve_left hC'
  by_cases hn : S.nested
  · rw [S.τ_nested_Q' hn z hQ']
    exact Filter.mem_of_superset ((hV.inter S.isOpen_Q').mem_nhds ⟨hzV, hQ'⟩)
      (fun y hy => ⟨y, hy.1, S.τ_nested_Q' hn y hy.2⟩)
  by_cases hP : z ∈ S.P
  · obtain ⟨h, hh⟩ := S.τ_homeo_P hn
    exact Filter.mem_of_superset
      ((surg_image_homeo S.isOpen_P' h hh hV).mem_nhds ⟨z, ⟨hzV, hP⟩, rfl⟩)
      (image_mono inter_subset_left)
  have hQ : z ∈ S.Q := ((S.cover z).resolve_left hP).resolve_left (hC hn)
  rw [S.τ_eq_self z hQ hQ']
  exact Filter.mem_of_superset
    (((hV.inter S.isOpen_Q).inter S.isOpen_Q').mem_nhds ⟨⟨hzV, hQ⟩, hQ'⟩)
    (fun y hy => ⟨y, hy.1.1, S.τ_eq_self y hy.1.2 hy.2⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_τ_openEmb, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:688-703, lib 73afa41051ce.
/-- Away from the curves that `τ` folds, `τ` is an open embedding. -/
theorem surg_τ_openEmb (S : CirclePlan d) {N : Set Disk} (hN : IsOpen N)
    (hNG : ∀ z ∈ N, z ∉ S.C' ∧ (¬ S.nested → z ∉ S.C)) :
    IsOpenEmbedding (N.domRestrict S.τ) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuousOn_iff_continuous_domRestrict.mp
      (fun z hz => (surg_τ_continuousAt S (hNG z hz).1 (hNG z hz).2).continuousWithinAt)
  · intro a b h
    exact Subtype.ext (S.τ_injective h)
  · intro U hU
    have : N.domRestrict S.τ '' U = S.τ '' (Subtype.val '' U) := by
      rw [Set.domRestrict_eq, image_comp]
    rw [this]
    apply surg_τ_image_open S (hN.isOpenMap_subtype_val U hU)
    rintro _ ⟨z, _, rfl⟩
    exact hNG z z.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_fst_C_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:705-712, lib 73afa41051ce.
theorem surg_fst_C_iff (S : CirclePlan d) (w : collisionPairs id d) :
    w.1.1 ∈ S.C ↔ w ∈ S.K := by
  constructor
  · intro h
    obtain ⟨v, hv, hvw⟩ := S.mem_K_of_fst w.1.1 w.1.2 w.2.1 w.2.2 h
    rwa [show v = w from Subtype.ext hvw] at hv
  · intro h
    rw [S.C_eq]; exact ⟨w, h, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_fst_C'_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:714-721, lib 73afa41051ce.
theorem surg_fst_C'_iff (S : CirclePlan d) (w : collisionPairs id d) :
    w.1.1 ∈ S.C' ↔ collisionSwap w ∈ S.K := by
  constructor
  · intro h
    obtain ⟨v, hv, hvw⟩ := S.mem_K_of_snd w.1.2 w.1.1 (Ne.symm w.2.1) w.2.2.symm h
    rwa [show v = collisionSwap w from Subtype.ext hvw] at hv
  · intro h
    rw [S.C'_eq]; exact ⟨collisionSwap w, h, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_snd_C'_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:723-730, lib 73afa41051ce.
theorem surg_snd_C'_iff (S : CirclePlan d) (w : collisionPairs id d) :
    w.1.2 ∈ S.C' ↔ w ∈ S.K := by
  constructor
  · intro h
    obtain ⟨v, hv, hvw⟩ := S.mem_K_of_snd w.1.1 w.1.2 w.2.1 w.2.2 h
    rwa [show v = w from Subtype.ext hvw] at hv
  · intro h
    rw [S.C'_eq]; exact ⟨w, h, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_clopen, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:732-803, lib 73afa41051ce.
/-- The surviving part of the double locus is clopen. -/
theorem surg_clopen (S : CirclePlan d) :
    IsClopen {w : collisionPairs id d |
      d w.1.1 ∉ d '' S.C ∧ w.1.1 ∈ range S.τ ∧ w.1.2 ∈ range S.τ} := by
  by_cases hn : S.nested
  · have h1 : IsClopen {w : collisionPairs id d | w.1.1 ∈ S.Q'} := by
      refine ⟨?_, S.isOpen_Q'.preimage (continuous_fst.comp continuous_subtype_val)⟩
      have : {w : collisionPairs id d | w.1.1 ∈ S.Q'} =
          ((fun w : collisionPairs id d => w.1.1) ⁻¹' S.P')ᶜ ∩ (collisionSwap ⁻¹' S.K)ᶜ := by
        ext w
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage,
          ← surg_fst_C'_iff S w]
        constructor
        · intro h
          exact ⟨fun h' => disjoint_left.mp S.disjoint_P'_Q' h' h,
            fun h' => disjoint_left.mp S.disjoint_Q'_C' h h'⟩
        · rintro ⟨h1, h2⟩
          exact ((S.cover' _).resolve_left h1).resolve_left h2
      rw [this]
      exact (S.isOpen_P'.preimage (continuous_fst.comp continuous_subtype_val)).isClosed_compl.inter
        (S.isClopen_K.isOpen.preimage collisionSwap.continuous).isClosed_compl
    have h2 : IsClopen {w : collisionPairs id d | w.1.2 ∈ S.Q'} := by
      refine ⟨?_, S.isOpen_Q'.preimage (continuous_snd.comp continuous_subtype_val)⟩
      have : {w : collisionPairs id d | w.1.2 ∈ S.Q'} =
          ((fun w : collisionPairs id d => w.1.2) ⁻¹' S.P')ᶜ ∩ (S.K)ᶜ := by
        ext w
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage,
          ← surg_snd_C'_iff S w]
        constructor
        · intro h
          exact ⟨fun h' => disjoint_left.mp S.disjoint_P'_Q' h' h,
            fun h' => disjoint_left.mp S.disjoint_Q'_C' h h'⟩
        · rintro ⟨h1, h2⟩
          exact ((S.cover' _).resolve_left h1).resolve_left h2
      rw [this]
      exact (S.isOpen_P'.preimage (continuous_snd.comp continuous_subtype_val)).isClosed_compl.inter
        S.isClopen_K.isOpen.isClosed_compl
    have : {w : collisionPairs id d |
        d w.1.1 ∉ d '' S.C ∧ w.1.1 ∈ range S.τ ∧ w.1.2 ∈ range S.τ} =
        {w : collisionPairs id d | w.1.1 ∈ S.Q'} ∩ {w : collisionPairs id d | w.1.2 ∈ S.Q'} := by
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff, S.range_τ_nested hn]
      constructor
      · rintro ⟨hΓ, h1, h2⟩
        have hΓ' := not_or.mp ((surg_mem_Γ_iff S w.1.1).not.mp hΓ)
        refine ⟨?_, ?_⟩
        · rcases h1 with h | h | h
          · exact h
          · exact absurd w.2.2 (S.innermost _ h _ w.2.1)
          · exact absurd h hΓ'.1
        · rcases h2 with h | h | h
          · exact h
          · exact absurd w.2.2.symm (S.innermost _ h _ (Ne.symm w.2.1))
          · exact absurd ⟨w.1.2, h, w.2.2.symm⟩ hΓ
      · rintro ⟨h1, h2⟩
        refine ⟨?_, Or.inl h1, Or.inl h2⟩
        rw [surg_mem_Γ_iff]
        rintro (h | h)
        · exact disjoint_left.mp S.disjoint_P'_Q' (S.case_nested hn (Or.inl h)) h1
        · exact disjoint_left.mp S.disjoint_Q'_C' h1 h
    rw [this]
    exact h1.inter h2
  · have hsurj := S.surjective_τ_disjoint hn
    have : {w : collisionPairs id d |
        d w.1.1 ∉ d '' S.C ∧ w.1.1 ∈ range S.τ ∧ w.1.2 ∈ range S.τ} =
        (S.K)ᶜ ∩ (collisionSwap ⁻¹' S.K)ᶜ := by
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, surg_mem_Γ_iff S,
        surg_fst_C_iff S, surg_fst_C'_iff S, not_or]
      exact ⟨fun h => h.1, fun h => ⟨h, hsurj _, hsurj _⟩⟩
    rw [this]
    exact S.isClopen_K.compl.inter (S.isClopen_K.preimage collisionSwap.continuous).compl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_exists_Γ, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:805-807, lib 73afa41051ce.
theorem surg_exists_Γ (S : CirclePlan d) : ∃ w : collisionPairs id d, d w.1.1 ∈ d '' S.C := by
  obtain ⟨w, hw⟩ := S.K_nonempty
  exact ⟨w, w.1.1, (surg_fst_C_iff S w).mpr hw, rfl⟩

end Plan
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:813-844, lib 73afa41051ce.
/-- Thin neighbourhoods `A ⊇ C`, `A' ⊇ C'`, tube functions `u, v` on `W` and a neighbourhood
`N₀` of the double circle `Γ = d '' C`. -/
structure SurgPre (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) (S : CirclePlan d) where
  A : Set Disk
  A' : Set Disk
  W : Set Y
  u : Y → ℝ
  v : Y → ℝ
  N₀ : Set Y
  isOpen_A : IsOpen A
  isOpen_A' : IsOpen A'
  C_A : S.C ⊆ A
  C'_A' : S.C' ⊆ A'
  disj : Disjoint A A'
  injA : InjOn d A
  injA' : InjOn d A'
  cross : ∀ z ∈ A, ∀ w ∈ A', d z = d w → z ∈ S.C ∧ w ∈ S.C'
  A_int : ∀ z ∈ A, ‖(z : ℂ)‖ < 1
  A'_int : ∀ z ∈ A', ‖(z : ℂ)‖ < 1
  A'_Q : A' ⊆ S.Q
  A_nest : S.nested → A ⊆ S.P'
  A_disj : ¬ S.nested → A ⊆ S.Q'
  tube : TubeFunctions q W u v
  Γ_W : d '' S.C ⊆ W
  hu : ∀ x ∈ W, u x = 0 ↔ x ∈ d '' A
  hv : ∀ x ∈ W, v x = 0 ↔ x ∈ d '' A'
  hv_pos : ∀ x ∈ W, x ∈ d '' A → (0 < v x ↔ x ∈ d '' (A ∩ S.P))
  hu_pos : ∀ x ∈ W, x ∈ d '' A' → (0 < u x ↔ x ∈ d '' (A' ∩ S.Q'))
  isOpen_N₀ : IsOpen N₀
  Γ_N₀ : d '' S.C ⊆ N₀
  N₀_sub : ∀ z, d z ∈ N₀ → z ∈ A ∨ z ∈ A'
  N₀_level : ∀ y ∈ N₀, ρ (q y) ≠ 0

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
namespace SurgPre
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {S : CirclePlan d} (P : SurgPre q ρ d S)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.cross_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:850-856, lib 73afa41051ce.
theorem cross_mem {z w : Disk} (hz : z ∈ P.A ∨ z ∈ P.A') (hw : w ∈ P.A ∨ w ∈ P.A')
    (hzw : z ≠ w) (h : d z = d w) : z ∈ S.C ∨ z ∈ S.C' := by
  rcases hz with hz | hz <;> rcases hw with hw | hw
  · exact absurd (P.injA hz hw h) hzw
  · exact Or.inl (P.cross z hz w hw h).1
  · exact Or.inr (P.cross w hw z hz h.symm).2
  · exact absurd (P.injA' hz hw h) hzw

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.double, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:858-860, lib 73afa41051ce.
theorem double {a b : Disk} (hab : a ≠ b) (h : d a = d b) (hN : d a ∈ P.N₀) :
    d a ∈ d '' S.C :=
  (surg_mem_Γ_iff S a).mpr (P.cross_mem (P.N₀_sub a hN) (P.N₀_sub b (h ▸ hN)) hab h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.sheets_Γ, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:862-865, lib 73afa41051ce.
theorem sheets_Γ {y : Y} (ha : y ∈ d '' P.A) (ha' : y ∈ d '' P.A') : y ∈ d '' S.C := by
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, hba⟩ := ha'
  exact ⟨a, (P.cross a ha b hb hba.symm).1, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.Γ_A, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:867-867, lib 73afa41051ce.
theorem Γ_A : d '' S.C ⊆ d '' P.A := image_mono P.C_A

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.Γ_A', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:869-869, lib 73afa41051ce.
theorem Γ_A' : d '' S.C ⊆ d '' P.A' := (surg_Γ_sub_C' S).trans (image_mono P.C'_A')

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.not_PC_of_A', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:871-875, lib 73afa41051ce.
theorem not_PC_of_A' {z : Disk} (hz : z ∈ P.A') : z ∉ S.P ∪ S.C := by
  have := P.A'_Q hz
  rintro (h | h)
  · exact disjoint_left.mp S.disjoint_P_Q h this
  · exact disjoint_left.mp S.disjoint_Q_C this h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.not_P'C'_of_A, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:877-881, lib 73afa41051ce.
theorem not_P'C'_of_A (hn : ¬ S.nested) {z : Disk} (hz : z ∈ P.A) : z ∉ S.P' ∪ S.C' := by
  have := P.A_disj hn hz
  rintro (h | h)
  · exact disjoint_left.mp S.disjoint_P'_Q' h this
  · exact disjoint_left.mp S.disjoint_Q'_C' this h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.classify_p, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:883-894, lib 73afa41051ce.
theorem classify_p {z : Disk} (hz : z ∈ P.A' ∪ S.P') (hN : d (S.τ z) ∈ P.N₀) :
    (S.τ z ∈ P.A ∧ S.τ z ∈ S.P ∪ S.C) ∨ (S.τ z = z ∧ z ∈ P.A' ∧ z ∈ S.Q') := by
  by_cases h : z ∈ S.P' ∪ S.C'
  · have h1 := S.τ_P'C' z h
    refine Or.inl ⟨?_, h1⟩
    rcases P.N₀_sub _ hN with h2 | h2
    · exact h2
    · exact absurd h1 (P.not_PC_of_A' h2)
  · have hA' : z ∈ P.A' := hz.resolve_right (fun h' => h (Or.inl h'))
    have hQ' : z ∈ S.Q' := ((S.cover' z).resolve_left (fun h' => h (Or.inl h'))).resolve_left
      (fun h' => h (Or.inr h'))
    exact Or.inr ⟨S.τ_eq_self z (P.A'_Q hA') hQ', hA', hQ'⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.classify_m, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:896-908, lib 73afa41051ce.
theorem classify_m (hn : ¬ S.nested) {z : Disk} (hz : z ∈ P.A ∪ S.P)
    (hN : d (S.τ z) ∈ P.N₀) :
    (S.τ z ∈ P.A' ∧ S.τ z ∈ S.P' ∪ S.C') ∨ (S.τ z = z ∧ z ∈ P.A ∧ z ∈ S.Q) := by
  by_cases h : z ∈ S.P ∪ S.C
  · have h1 := S.τ_PC hn z h
    refine Or.inl ⟨?_, h1⟩
    rcases P.N₀_sub _ hN with h2 | h2
    · exact absurd h1 (P.not_P'C'_of_A hn h2)
    · exact h2
  · have hA : z ∈ P.A := hz.resolve_right (fun h' => h (Or.inl h'))
    have hQ : z ∈ S.Q := ((S.cover z).resolve_left (fun h' => h (Or.inl h'))).resolve_left
      (fun h' => h (Or.inr h'))
    exact Or.inr ⟨S.τ_eq_self z hQ (P.A_disj hn hA), hA, hQ⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.corner_p, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:910-920, lib 73afa41051ce.
theorem corner_p {z : Disk} (hz : z ∈ P.A' ∪ S.P') (hW : d (S.τ z) ∈ P.W)
    (hN : d (S.τ z) ∈ P.N₀) : d (S.τ z) ∈ corner P.u P.v := by
  rcases P.classify_p hz hN with ⟨hA, hPC⟩ | ⟨hτ, hA', hQ'⟩
  · have hu0 : P.u (d (S.τ z)) = 0 := (P.hu _ hW).mpr ⟨_, hA, rfl⟩
    refine Or.inl ⟨hu0, ?_⟩
    rcases hPC with hP | hC
    · exact ((P.hv_pos _ hW ⟨_, hA, rfl⟩).mpr ⟨_, ⟨hA, hP⟩, rfl⟩).le
    · exact ((P.hv _ hW).mpr (P.Γ_A' ⟨_, hC, rfl⟩)).symm.le
  · rw [hτ] at hW ⊢
    exact Or.inr ⟨(P.hv _ hW).mpr ⟨z, hA', rfl⟩,
      ((P.hu_pos _ hW ⟨z, hA', rfl⟩).mpr ⟨z, ⟨hA', hQ'⟩, rfl⟩).le⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.corner_m, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:922-951, lib 73afa41051ce.
theorem corner_m (hn : ¬ S.nested) {z : Disk} (hz : z ∈ P.A ∪ S.P) (hW : d (S.τ z) ∈ P.W)
    (hN : d (S.τ z) ∈ P.N₀) : d (S.τ z) ∈ corner (fun x => -P.u x) (fun x => -P.v x) := by
  rcases P.classify_m hn hz hN with ⟨hA', hPC'⟩ | ⟨hτ, hA, hQ⟩
  · have hv0 : P.v (d (S.τ z)) = 0 := (P.hv _ hW).mpr ⟨_, hA', rfl⟩
    have hle : P.u (d (S.τ z)) ≤ 0 := by
      rcases hPC' with hP' | hC'
      · refine not_lt.mp fun hpos => ?_
        obtain ⟨b, ⟨hbA', hbQ'⟩, hb⟩ := (P.hu_pos _ hW ⟨_, hA', rfl⟩).mp hpos
        have := P.injA' hbA' hA' hb
        rw [this] at hbQ'
        exact disjoint_left.mp S.disjoint_P'_Q' hP' hbQ'
      · exact ((P.hu _ hW).mpr (P.Γ_A ((surg_mem_Γ_iff S _).mpr (Or.inr hC')))).le
    refine Or.inr ⟨?_, ?_⟩
    · show -P.v (d (S.τ z)) = 0
      rw [hv0, neg_zero]
    · show 0 ≤ -P.u (d (S.τ z))
      linarith
  · rw [hτ] at hW ⊢
    have hu0 : P.u (d z) = 0 := (P.hu _ hW).mpr ⟨z, hA, rfl⟩
    have hle : P.v (d z) ≤ 0 := by
      refine not_lt.mp fun hpos => ?_
      obtain ⟨b, ⟨hbA, hbP⟩, hb⟩ := (P.hv_pos _ hW ⟨z, hA, rfl⟩).mp hpos
      have := P.injA hbA hA hb
      rw [this] at hbP
      exact disjoint_left.mp S.disjoint_P_Q hbP hQ
    refine Or.inl ⟨?_, ?_⟩
    · show -P.u (d z) = 0
      rw [hu0, neg_zero]
    · show 0 ≤ -P.v (d z)
      linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.surj_p_of_PC, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:953-957, lib 73afa41051ce.
theorem surj_p_of_PC {a : Disk} (ha : a ∈ S.P ∪ S.C) :
    ∃ z ∈ P.A' ∪ S.P', d (S.τ z) = d a := by
  rw [← S.image_τ_P'C'] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  exact ⟨z, hz.elim (fun h => Or.inr h) (fun h => Or.inl (P.C'_A' h)), rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.surj_p, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:959-975, lib 73afa41051ce.
theorem surj_p {y : Y} (hy : y ∈ corner P.u P.v) (hW : y ∈ P.W) :
    ∃ z ∈ P.A' ∪ S.P', d (S.τ z) = y := by
  have hΓ : y ∈ d '' S.C → ∃ z ∈ P.A' ∪ S.P', d (S.τ z) = y := by
    rintro ⟨c, hc, rfl⟩
    exact P.surj_p_of_PC (Or.inr hc)
  rcases hy with ⟨hu0, hv⟩ | ⟨hv0, hu⟩
  · obtain ⟨a, ha, rfl⟩ := (P.hu _ hW).mp hu0
    rcases hv.lt_or_eq with hvpos | hveq
    · obtain ⟨b, ⟨_, hbP⟩, hb⟩ := (P.hv_pos _ hW ⟨a, ha, rfl⟩).mp hvpos
      rw [← hb]
      exact P.surj_p_of_PC (Or.inl hbP)
    · exact hΓ (P.sheets_Γ ⟨a, ha, rfl⟩ ((P.hv _ hW).mp hveq.symm))
  · obtain ⟨a, ha, rfl⟩ := (P.hv _ hW).mp hv0
    rcases hu.lt_or_eq with hupos | hueq
    · obtain ⟨b, ⟨hbA', hbQ'⟩, hb⟩ := (P.hu_pos _ hW ⟨a, ha, rfl⟩).mp hupos
      exact ⟨b, Or.inl hbA', by rw [S.τ_eq_self b (P.A'_Q hbA') hbQ', hb]⟩
    · exact hΓ (P.sheets_Γ ((P.hu _ hW).mp hueq.symm) ⟨a, ha, rfl⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.surj_m_of_P'C', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:977-981, lib 73afa41051ce.
theorem surj_m_of_P'C' (hn : ¬ S.nested) {a : Disk} (ha : a ∈ S.P' ∪ S.C') :
    ∃ z ∈ P.A ∪ S.P, d (S.τ z) = d a := by
  rw [← S.image_τ_PC hn] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  exact ⟨z, hz.elim (fun h => Or.inr h) (fun h => Or.inl (P.C_A h)), rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.surj_m, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:983-1019, lib 73afa41051ce.
theorem surj_m (hn : ¬ S.nested) {y : Y}
    (hy : y ∈ corner (fun x => -P.u x) (fun x => -P.v x)) (hW : y ∈ P.W) :
    ∃ z ∈ P.A ∪ S.P, d (S.τ z) = y := by
  have hΓ : y ∈ d '' S.C → ∃ z ∈ P.A ∪ S.P, d (S.τ z) = y := by
    intro h
    obtain ⟨c', hc', rfl⟩ := surg_Γ_sub_C' S h
    exact P.surj_m_of_P'C' hn (Or.inr hc')
  rcases hy with ⟨hu0, hv⟩ | ⟨hv0, hu⟩
  · have hu0' : P.u y = 0 := by
      have h : -P.u y = 0 := hu0
      linarith
    have hv' : 0 ≤ -P.v y := hv
    obtain ⟨a, ha, rfl⟩ := (P.hu _ hW).mp hu0'
    by_cases hv0 : P.v (d a) = 0
    · exact hΓ (P.sheets_Γ ⟨a, ha, rfl⟩ ((P.hv _ hW).mp hv0))
    · have haP : a ∉ S.P := fun h => by
        have := (P.hv_pos _ hW ⟨a, ha, rfl⟩).mpr ⟨a, ⟨ha, h⟩, rfl⟩
        linarith
      have haC : a ∉ S.C := fun h => hv0 ((P.hv _ hW).mpr (P.Γ_A' ⟨a, h, rfl⟩))
      have haQ : a ∈ S.Q := ((S.cover a).resolve_left haP).resolve_left haC
      exact ⟨a, Or.inl ha, by rw [S.τ_eq_self a haQ (P.A_disj hn ha)]⟩
  · have hv0' : P.v y = 0 := by
      have h : -P.v y = 0 := hv0
      linarith
    have hu' : 0 ≤ -P.u y := hu
    obtain ⟨a, ha, rfl⟩ := (P.hv _ hW).mp hv0'
    by_cases hu0 : P.u (d a) = 0
    · exact hΓ (P.sheets_Γ ((P.hu _ hW).mp hu0) ⟨a, ha, rfl⟩)
    · have haQ' : a ∉ S.Q' := fun h => by
        have := (P.hu_pos _ hW ⟨a, ha, rfl⟩).mpr ⟨a, ⟨ha, h⟩, rfl⟩
        linarith
      have : a ∈ S.P' ∪ S.C' := by
        rcases S.cover' a with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h haQ'
      exact P.surj_m_of_P'C' hn this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.injOn_p, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:1021-1034, lib 73afa41051ce.
theorem injOn_p :
    InjOn (fun z => d (S.τ z)) ((P.A' ∪ S.P') ∩ (fun z => d (S.τ z)) ⁻¹' P.N₀) := by
  intro z hz w hw h
  apply S.τ_injective
  have h' : d (S.τ z) = d (S.τ w) := h
  rcases P.classify_p hz.1 hz.2 with ⟨hzA, -⟩ | ⟨hzτ, hzA', hzQ'⟩ <;>
    rcases P.classify_p hw.1 hw.2 with ⟨hwA, -⟩ | ⟨hwτ, hwA', hwQ'⟩
  · exact P.injA hzA hwA h'
  · rw [hwτ] at h' ⊢
    exact absurd (P.cross _ hzA _ hwA' h').2 (disjoint_left.mp S.disjoint_Q'_C' hwQ')
  · rw [hzτ] at h' ⊢
    exact absurd (P.cross _ hwA _ hzA' h'.symm).2 (disjoint_left.mp S.disjoint_Q'_C' hzQ')
  · rw [hzτ, hwτ] at h' ⊢
    exact P.injA' hzA' hwA' h'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.injOn_m, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:1036-1049, lib 73afa41051ce.
theorem injOn_m (hn : ¬ S.nested) :
    InjOn (fun z => d (S.τ z)) ((P.A ∪ S.P) ∩ (fun z => d (S.τ z)) ⁻¹' P.N₀) := by
  intro z hz w hw h
  apply S.τ_injective
  have h' : d (S.τ z) = d (S.τ w) := h
  rcases P.classify_m hn hz.1 hz.2 with ⟨hzA', -⟩ | ⟨hzτ, hzA, hzQ⟩ <;>
    rcases P.classify_m hn hw.1 hw.2 with ⟨hwA', -⟩ | ⟨hwτ, hwA, hwQ⟩
  · exact P.injA' hzA' hwA' h'
  · rw [hwτ] at h' ⊢
    exact absurd (P.cross _ hwA _ hzA' h'.symm).1 (disjoint_left.mp S.disjoint_Q_C hwQ)
  · rw [hzτ] at h' ⊢
    exact absurd (P.cross _ hzA _ hwA' h').1 (disjoint_left.mp S.disjoint_Q_C hzQ)
  · rw [hzτ, hwτ] at h' ⊢
    exact P.injA hzA hwA h'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.cover, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:1051-1076, lib 73afa41051ce.
theorem cover {z : Disk} (hN : d (S.τ z) ∈ P.N₀) :
    z ∈ P.A' ∪ S.P' ∨ (¬ S.nested ∧ z ∈ P.A ∪ S.P) := by
  by_cases hz : z ∈ S.P' ∪ S.C'
  · left
    rcases hz with h | h
    · exact Or.inr h
    · exact Or.inl (P.C'_A' h)
  have hQ' : z ∈ S.Q' := ((S.cover' z).resolve_left (fun h => hz (Or.inl h))).resolve_left
    (fun h => hz (Or.inr h))
  by_cases hn : S.nested
  · rw [S.τ_nested_Q' hn z hQ'] at hN
    rcases P.N₀_sub z hN with hA | hA'
    · exact absurd (P.A_nest hn hA) (fun h => disjoint_left.mp S.disjoint_P'_Q' h hQ')
    · exact Or.inl (Or.inl hA')
  by_cases hPC : z ∈ S.P ∪ S.C
  · right
    refine ⟨hn, ?_⟩
    rcases hPC with h | h
    · exact Or.inr h
    · exact Or.inl (P.C_A h)
  have hQ : z ∈ S.Q := ((S.cover z).resolve_left (fun h => hPC (Or.inl h))).resolve_left
    (fun h => hPC (Or.inr h))
  rw [S.τ_eq_self z hQ hQ'] at hN
  rcases P.N₀_sub z hN with hA | hA'
  · exact Or.inr ⟨hn, Or.inl hA⟩
  · exact Or.inl (Or.inl hA')

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.not_good, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:1078-1087, lib 73afa41051ce.
theorem not_good {z : Disk} (hz : ¬ (z ∉ S.C' ∧ (¬ S.nested → z ∉ S.C))) :
    d (S.τ z) ∈ d '' S.C ∧ (z ∈ P.A' ∪ S.P' ∨ (¬ S.nested ∧ z ∈ P.A ∪ S.P)) := by
  by_cases hC' : z ∈ S.C'
  · rw [(S.τ_C' z hC').2]
    exact ⟨(surg_mem_Γ_iff S z).mpr (Or.inr hC'), Or.inl (Or.inl (P.C'_A' hC'))⟩
  · have h : ¬ S.nested ∧ z ∈ S.C := by
      by_contra h
      exact hz ⟨hC', fun hn hC => h ⟨hn, hC⟩⟩
    rw [(S.τ_C h.1 z h.2).2]
    exact ⟨⟨z, h.2, rfl⟩, Or.inr ⟨h.1, Or.inl (P.C_A h.2)⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.SurgPre.toData, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:1090-1188, lib 73afa41051ce.
include P in
/-- Rounding both corners gives the surgery data. -/
theorem toData (hq : IsLocalHomeomorph q) : Nonempty (SurgData q ρ d) := by
  classical
  have hΓ : IsCompact (d '' S.C) := S.isCompact_C.image d.continuous
  have hΓuv : ∀ x ∈ d '' S.C, P.u x = 0 ∧ P.v x = 0 := fun x hx =>
    ⟨(P.hu x (P.Γ_W hx)).mpr (P.Γ_A hx), (P.hv x (P.Γ_W hx)).mpr (P.Γ_A' hx)⟩
  have hzero : ∀ x ∈ P.W, P.u x = 0 → P.v x = 0 → x ∈ d '' S.C := fun x hx hu hv =>
    P.sheets_Γ ((P.hu x hx).mp hu) ((P.hv x hx).mp hv)
  obtain ⟨ε, F, Wa, R, hε, hF, hWa, hΓF, hFWa, hWaN, hid, hcont, hinj, hmapsF, hround, hsurj,
    hmoved, hchart⟩ :=
    TubeFunctions.exists_rounding hq P.tube hΓ P.Γ_W hΓuv hzero P.isOpen_N₀ P.Γ_N₀
  have hrp : SurgRound q P.u P.v ε F Wa R :=
    ⟨hε, hF, hWa, hFWa, hid, hcont, hinj, hmapsF, hround, hsurj,
      fun y hy h => (hmoved y hy h).2.1, hchart⟩
  obtain ⟨ε', F', Wa', R', hrm, hWa'N, hΓF', hnest⟩ : ∃ (ε' : ℝ) (F' Wa' : Set Y) (R' : Y → Y),
      SurgRound q (fun x => -P.u x) (fun x => -P.v x) ε' F' Wa' R' ∧ Wa' ⊆ P.W ∩ P.N₀ ∧
      (¬ S.nested → d '' S.C ⊆ F') ∧ (S.nested → Wa' = ∅) := by
    by_cases hn : S.nested
    · exact ⟨1, ∅, ∅, id, SurgRound.trivial q _ _, empty_subset _, fun h => absurd hn h,
        fun _ => rfl⟩
    · obtain ⟨ε', F', Wa', R', hε', hF', hWa', hΓF', hFWa', hWaN', hid', hcont', hinj',
        hmapsF', hround', hsurj', hmoved', hchart'⟩ :=
        TubeFunctions.exists_rounding hq P.tube.neg hΓ P.Γ_W
          (fun x hx => ⟨by simp [(hΓuv x hx).1], by simp [(hΓuv x hx).2]⟩)
          (fun x hx hu hv => hzero x hx (neg_eq_zero.mp hu) (neg_eq_zero.mp hv))
          P.isOpen_N₀ P.Γ_N₀
      exact ⟨ε', F', Wa', R', ⟨hε', hF', hWa', hFWa', hid', hcont', hinj', hmapsF', hround',
        hsurj', fun y hy h => (hmoved' y hy h).2.1, hchart'⟩, hWaN',
        fun _ => hΓF'.trans interior_subset, fun h => absurd h hn⟩
  have hWW : ∀ y ∈ Wa ∪ Wa', y ∈ P.W ∧ y ∈ P.N₀ := by
    rintro y (hy | hy)
    · exact hWaN hy
    · exact hWa'N hy
  have hΩm : IsOpen {z : Disk | ¬ S.nested ∧ z ∈ P.A ∪ S.P} := by
    by_cases hn : S.nested
    · have : {z : Disk | ¬ S.nested ∧ z ∈ P.A ∪ S.P} = ∅ := by
        ext z; simp [hn]
      rw [this]; exact isOpen_empty
    · have : {z : Disk | ¬ S.nested ∧ z ∈ P.A ∪ S.P} = P.A ∪ S.P := by
        ext z; simp [hn]
      rw [this]; exact P.isOpen_A.union S.isOpen_P
  have hdisj : Disjoint (P.A' ∪ S.P') {z : Disk | ¬ S.nested ∧ z ∈ P.A ∪ S.P} := by
    rw [disjoint_left]
    rintro z hz ⟨hn, hz'⟩
    rcases hz with h | h <;> rcases hz' with h' | h'
    · exact disjoint_left.mp P.disj h' h
    · exact P.not_PC_of_A' h (Or.inl h')
    · exact P.not_P'C'_of_A hn h' (Or.inl h)
    · exact disjoint_left.mp (S.case_disjoint hn) (Or.inr h') (Or.inr h)
  exact ⟨{
    τ := S.τ
    Ωp := P.A' ∪ S.P'
    Ωm := {z | ¬ S.nested ∧ z ∈ P.A ∪ S.P}
    Good := {z | z ∉ S.C' ∧ (¬ S.nested → z ∉ S.C)}
    Γ := d '' S.C
    u := P.u
    v := P.v
    ε := ε
    ε' := ε'
    F := F
    F' := F'
    Wa := Wa
    Wa' := Wa'
    R := R
    R' := R'
    cont := S.continuous_d_τ
    inj := S.τ_injective
    norm := surg_norm S
    boundary := fun z hz => surg_boundary S hz
    isOpen_Ωp := P.isOpen_A'.union S.isOpen_P'
    isOpen_Ωm := hΩm
    disj := hdisj
    int_p := fun z hz => hz.elim (P.A'_int z) (fun h => S.P'C'_int z (Or.inl h))
    int_m := fun z hz => hz.2.elim (P.A_int z) (fun h => S.PC_int z (Or.inl h))
    rp := hrp
    rm := hrm
    corner_p := fun z hz hy => P.corner_p hz (hWW _ hy).1 (hWW _ hy).2
    corner_m := fun z hz hy => P.corner_m hz.1 hz.2 (hWW _ hy).1 (hWW _ hy).2
    surj_p := fun y hy => P.surj_p hy.1 (hWaN hy.2).1
    surj_m := fun y hy => by
      have hn : ¬ S.nested := fun h => by
        have := hy.2
        rw [hnest h] at this
        exact this
      obtain ⟨z, hz, hzy⟩ := P.surj_m hn hy.1 (hWa'N hy.2).1
      exact ⟨z, ⟨hn, hz⟩, hzy⟩
    injOn_p := fun z hz w hw h =>
      P.injOn_p ⟨hz.1, (hWaN hz.2).2⟩ ⟨hw.1, (hWaN hw.2).2⟩ h
    injOn_m := fun z hz w hw h =>
      P.injOn_m hz.1.1 ⟨hz.1.2, (hWa'N hz.2).2⟩ ⟨hw.1.2, (hWa'N hw.2).2⟩ h
    cover := fun z hz => P.cover (hWW _ hz).2
    double := fun z w hzw h hy => P.double (fun h' => hzw (S.τ_injective h')) h (hWW _ hy).2
    Γ_F := hΓF.trans interior_subset
    Γ_F' := fun z hz hy => hΓF' hz.1 hy
    good := fun N hN hNG => surg_τ_openEmb S hN hNG
    not_good := fun z hz => P.not_good hz
    level := fun y hy => P.N₀_level y (hWW y hy).2
    clopen := surg_clopen S
    exists_Γ := surg_exists_Γ S }⟩

end SurgPre
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
section Construction
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_thin, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:1198-1218, lib 73afa41051ce.
theorem surg_thin [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.JordanTheorems] (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) (S : CirclePlan d) :
    ∃ A A' : Set Disk, IsOpen A ∧ IsOpen A' ∧ S.C ⊆ A ∧ S.C' ⊆ A' ∧ Disjoint A A' ∧
      InjOn d A ∧ InjOn d A' ∧ (∀ z ∈ A, ∀ w ∈ A', d z = d w → z ∈ S.C ∧ w ∈ S.C') ∧
      (∀ z ∈ A, ‖(z : ℂ)‖ < 1) ∧ (∀ z ∈ A', ‖(z : ℂ)‖ < 1) ∧ A' ⊆ S.Q ∧
      (S.nested → A ⊆ S.P') ∧ (¬ S.nested → A ⊆ S.Q') := by
  obtain ⟨M, hM, hCM, hMn, hMd⟩ : ∃ M : Set Disk, IsOpen M ∧ S.C ⊆ M ∧
      (S.nested → M ⊆ S.P') ∧ (¬ S.nested → M ⊆ S.Q') := by
    by_cases h : S.nested
    · exact ⟨S.P', S.isOpen_P', fun z hz => S.case_nested h (Or.inl hz), fun _ => subset_rfl,
        fun h' => absurd h h'⟩
    · exact ⟨S.Q', S.isOpen_Q', surg_C_Q' S h, fun h' => absurd h' h, fun _ => subset_rfl⟩
  have hB : IsOpen {z : Disk | ‖(z : ℂ)‖ < 1} :=
    isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  obtain ⟨A, A', hA, hA', hCA, hC'A', hAN, hA'N', hdis, hiA, hiA', hcross⟩ :=
    S.exists_thin hq hd hn (hM.inter hB) (S.isOpen_Q.inter hB)
      (fun z hz => ⟨hCM hz, S.PC_int z (Or.inr hz)⟩)
      (fun z hz => ⟨surg_C'_Q S hz, S.P'C'_int z (Or.inr hz)⟩)
  exact ⟨A, A', hA, hA', hCA, hC'A', hdis, hiA, hiA', hcross, fun z hz => (hAN hz).2,
    fun z hz => (hA'N' hz).2, fun z hz => (hA'N' hz).1, fun h z hz => hMn h (hAN hz).1,
    fun h z hz => hMd h (hAN hz).1⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_tube, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:1220-1252, lib 73afa41051ce.
theorem surg_tube (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) (S : CirclePlan d) {A A' : Set Disk} (hA : IsOpen A)
    (hA' : IsOpen A') (hAA' : Disjoint A A') (hCA : S.C ⊆ A) (hC'A' : S.C' ⊆ A')
    (hiA : InjOn d A) (hiA' : InjOn d A')
    (hcross : ∀ z ∈ A, ∀ w ∈ A', d z = d w → z ∈ S.C ∧ w ∈ S.C') :
    ∃ (W : Set Y) (u v : Y → ℝ), TubeFunctions q W u v ∧ d '' S.C ⊆ W ∧
      ∀ x ∈ W, (u x = 0 ↔ x ∈ d '' A) ∧ (v x = 0 ↔ x ∈ d '' A') ∧
        (x ∈ d '' A → (0 < v x ↔ x ∈ d '' (A ∩ S.P))) ∧
        (x ∈ d '' A' → (0 < u x ↔ x ∈ d '' (A' ∩ S.Q'))) := by
  have hpair : ∀ z ∈ S.C, ∃ w ∈ S.C', d z = d w := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := surg_Γ_sub_C' S ⟨z, hz, rfl⟩
    exact ⟨w, hw, hwz.symm⟩
  have hpair' : ∀ w ∈ S.C', ∃ z ∈ S.C, d z = d w := by
    intro w hw
    rw [S.C'_eq] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v.1.1, by rw [S.C_eq]; exact ⟨v, hv, rfl⟩, v.2.2⟩
  have hΓ : IsCompact (d '' S.C) := S.isCompact_C.image d.continuous
  apply exists_global_tube hq hΓ
  · intro p hp
    exact exists_local_tube_chart hq hd hn hA hA' hAA' hCA hC'A' hiA hiA' hcross hpair hpair'
      (fun z hz => S.PC_int z (Or.inr hz)) S.isOpen_P S.isOpen_Q S.disjoint_P_Q S.disjoint_P_C
      S.disjoint_Q_C S.cover S.C_subset_closure_P S.C_subset_closure_Q S.isOpen_Q' S.isOpen_P'
      S.disjoint_P'_Q'.symm S.disjoint_Q'_C' S.disjoint_P'_C'
      (fun z => by
        rcases S.cover' z with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h)
      S.C'_subset_closure_Q' S.C'_subset_closure_P' p hp
  · intro x hx
    exact ⟨image_mono hCA hx, image_mono hC'A' (surg_Γ_sub_C' S hx)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_N₀, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:1254-1274, lib 73afa41051ce.
theorem surg_N₀ (hq : IsLocalHomeomorph q) (hρ : Continuous ρ) (hd : GoodImmersion q ρ d)
    (S : CirclePlan d) {A A' : Set Disk} (hA : IsOpen A) (hA' : IsOpen A') (hCA : S.C ⊆ A)
    (hC'A' : S.C' ⊆ A') :
    ∃ N₀ : Set Y, IsOpen N₀ ∧ d '' S.C ⊆ N₀ ∧ (∀ z, d z ∈ N₀ → z ∈ A ∨ z ∈ A') ∧
      ∀ y ∈ N₀, ρ (q y) ≠ 0 := by
  refine ⟨{y | ρ (q y) ≠ 0} ∩ (d '' (A ∪ A')ᶜ)ᶜ, ?_, ?_, ?_, fun y hy => hy.1⟩
  · apply IsOpen.inter
    · exact isOpen_ne_fun (hρ.comp hq.continuous) continuous_const
    · exact ((hA.union hA').isClosed_compl.isCompact.image d.continuous).isClosed.isOpen_compl
  · rintro _ ⟨c, hc, rfl⟩
    refine ⟨fun h => ?_, ?_⟩
    · have := (hd.2.1 c).mp h
      exact absurd this (S.PC_int c (Or.inr hc)).ne
    · rintro ⟨z, hz, hzc⟩
      apply hz
      rcases (surg_mem_Γ_iff S z).mp ⟨c, hc, hzc.symm⟩ with h | h
      · exact Or.inl (hCA h)
      · exact Or.inr (hC'A' h)
  · intro z hz
    by_contra h
    exact hz.2 ⟨z, h, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.surg_exists_pre, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Surgery.lean:1276-1286, lib 73afa41051ce.
theorem surg_exists_pre [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.JordanTheorems] (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d) (S : CirclePlan d) :
    Nonempty (SurgPre q ρ d S) := by
  obtain ⟨A, A', hA, hA', hCA, hC'A', hdis, hiA, hiA', hcross, hAint, hA'int, hA'Q, hAn, hAd⟩ :=
    surg_thin hq hd hn S
  obtain ⟨W, u, v, htube, hΓW, hW⟩ :=
    surg_tube hq hd hn S hA hA' hdis hCA hC'A' hiA hiA' hcross
  obtain ⟨N₀, hN₀, hΓN₀, hN₀sub, hN₀lev⟩ := surg_N₀ hq hρ hd S hA hA' hCA hC'A'
  exact ⟨⟨A, A', W, u, v, N₀, hA, hA', hCA, hC'A', hdis, hiA, hiA', hcross, hAint, hA'int, hA'Q,
    hAn, hAd, htube, hΓW, fun x hx => (hW x hx).1, fun x hx => (hW x hx).2.1,
    fun x hx => (hW x hx).2.2.1, fun x hx => (hW x hx).2.2.2, hN₀, hΓN₀, hN₀sub, hN₀lev⟩⟩

end Construction
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
