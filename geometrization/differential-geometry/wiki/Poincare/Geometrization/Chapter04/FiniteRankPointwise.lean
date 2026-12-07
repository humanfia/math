module

public import Poincare.Geometrization.Chapter04.RankExclusionChart

@[expose] public section

/-!
# GC blueprint, Chapter 4: pointwise paired configurations

This file supplies the pointwise configuration language used by AC28's
maximal-rank argument.  A configuration has its center in a specified set
`O`, all its anchors in a specified comparison region `Ω`, and strict
opposite- and cross-angle bounds of quality `τ` at its center.  When `O` is
open and contained in `Ω`, it gives the initial data for AC23 with parameter
`δ = 2 * τ`.  The pointwise conclusion of AC26 gives one more pair in this
same language.
-/

open Set Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- A rank-`m` paired configuration of quality `τ`, with its center in `O`
and every anchor in `Ω`.  Openness and comparison assumptions on these sets
are supplied when the configuration is used to construct a local packet. -/
structure PointwisePairedConfiguration
    (X : Type*) [MetricSpace X] (Ω O : Set X) (m : ℕ) (τ : ℝ) where
  center : X
  center_mem_open : center ∈ O
  anchor : Fin m → Bool → X
  anchor_injective :
    Function.Injective (fun p : Fin m × Bool ↦ anchor p.1 p.2)
  anchor_mem_region : ∀ i side, anchor i side ∈ Ω
  opposite_angle : ∀ i,
    Real.pi - τ <
      hyperbolicComparisonAngle center (anchor i false) (anchor i true)
  cross_angle : ∀ {i j}, i ≠ j → ∀ side₁ side₂,
    Real.pi / 2 - τ <
      hyperbolicComparisonAngle center (anchor i side₁) (anchor j side₂)

namespace PointwisePairedConfiguration

/-- A pointwise configuration centered in an open subset of the comparison
region is precisely the initial quality-`δ/2` input of AC23 for `δ = 2τ`. -/
def toInitialPairedConfiguration
    {X : Type*} [MetricSpace X] {Ω O : Set X} {m : ℕ} {τ : ℝ}
    (C : PointwisePairedConfiguration X Ω O m τ)
    (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω) :
    InitialPairedConfiguration X C.center m (2 * τ) where
  region := Ω
  region_mem_nhds := Filter.mem_of_superset (hO.mem_nhds C.center_mem_open) hOΩ
  anchor := C.anchor
  anchor_injective := C.anchor_injective
  anchor_mem_region := C.anchor_mem_region
  opposite_at_base := by
    intro i
    simpa only [show 2 * τ / 2 = τ by ring] using C.opposite_angle i
  cross_at_base := by
    intro i j hij side₁ side₂
    simpa only [show 2 * τ / 2 = τ by ring] using C.cross_angle hij side₁ side₂
  four_point := hfour

@[simp] theorem toInitialPairedConfiguration_region
    {X : Type*} [MetricSpace X] {Ω O : Set X} {m : ℕ} {τ : ℝ}
    (C : PointwisePairedConfiguration X Ω O m τ)
    (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω) :
    (C.toInitialPairedConfiguration hO hOΩ hfour).region = Ω := rfl

@[simp] theorem toInitialPairedConfiguration_anchor
    {X : Type*} [MetricSpace X] {Ω O : Set X} {m : ℕ} {τ : ℝ}
    (C : PointwisePairedConfiguration X Ω O m τ)
    (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω) :
    (C.toInitialPairedConfiguration hO hOΩ hfour).anchor = C.anchor := rfl

end PointwisePairedConfiguration

/-- Append `(x,y)` as the last pair, preserving the old pair indices through
`Fin.castSucc`. -/
def rankIncreasedAnchor
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (x y : X) : Fin (m + 1) → Bool → X :=
  Fin.lastCases (addedPairAnchor x y) P.anchor

@[simp] theorem rankIncreasedAnchor_castSucc
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (x y : X) (i : Fin m) (side : Bool) :
    rankIncreasedAnchor P x y i.castSucc side = P.anchor i side := by
  simp [rankIncreasedAnchor]

@[simp] theorem rankIncreasedAnchor_last
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (x y : X) (side : Bool) :
    rankIncreasedAnchor P x y (Fin.last m) side = addedPairAnchor x y side := by
  simp [rankIncreasedAnchor]

namespace RankIncreasedPacketAt

/-- All the old and new anchors are distinct.  The mixed cases use the
distinctness fields of AC26, and the last-pair case uses `x ≠ y`. -/
theorem rankIncreasedAnchor_injective
    {X : Type*} [MetricSpace X] {m : ℕ} {δ β a A : ℝ}
    {P : PairedPacket X m δ a A} {x y : X}
    (Q : RankIncreasedPacketAt P β x y) :
    Function.Injective
      (fun p : Fin (m + 1) × Bool ↦ rankIncreasedAnchor P x y p.1 p.2) := by
  rintro ⟨i, side₁⟩ ⟨j, side₂⟩ h
  cases i using Fin.lastCases with
  | last =>
      cases j using Fin.lastCases with
      | last =>
          have hinj : Function.Injective (addedPairAnchor x y) := by
            intro s t hst
            cases s <;> cases t <;>
              simp_all [addedPairAnchor, Q.new_anchors_ne, Ne.symm Q.new_anchors_ne]
          exact Prod.ext rfl (hinj (by simpa only [rankIncreasedAnchor_last] using h))
      | cast j =>
          simp only [rankIncreasedAnchor_last, rankIncreasedAnchor_castSucc] at h
          cases side₁ with
          | false => exact (Q.left_ne_old j side₂ h).elim
          | true => exact (Q.right_ne_old j side₂ h).elim
  | cast i =>
      cases j using Fin.lastCases with
      | last =>
          simp only [rankIncreasedAnchor_last, rankIncreasedAnchor_castSucc] at h
          cases side₂ with
          | false => exact (Q.left_ne_old i side₁ h.symm).elim
          | true => exact (Q.right_ne_old i side₁ h.symm).elim
      | cast j =>
          simp only [rankIncreasedAnchor_castSucc] at h
          have hold : (i, side₁) = (j, side₂) := P.anchor_injective h
          exact congrArg (fun p : Fin m × Bool ↦ (p.1.castSucc, p.2)) hold

/-- Adjoining the AC26 endpoints produces a rank-`m+1` pointwise
configuration.  Region containment is enough; equality is not needed. -/
def toPointwisePairedConfiguration
    {X : Type*} [MetricSpace X] {m : ℕ} {δ β a A : ℝ}
    {P : PairedPacket X m δ a A} {x y : X}
    (Q : RankIncreasedPacketAt P β x y)
    {Ω O : Set X} (hPO : P.domain ⊆ O) (hPΩ : P.region ⊆ Ω) :
    PointwisePairedConfiguration X Ω O (m + 1) β where
  center := Q.point
  center_mem_open := hPO Q.point_mem_domain
  anchor := rankIncreasedAnchor P x y
  anchor_injective := Q.rankIncreasedAnchor_injective
  anchor_mem_region := by
    intro i side
    cases i using Fin.lastCases with
    | last =>
        simp only [rankIncreasedAnchor_last]
        cases side with
        | false => exact hPΩ Q.left_mem_region
        | true => exact hPΩ Q.right_mem_region
    | cast i =>
        simpa only [rankIncreasedAnchor_castSucc] using hPΩ (P.anchor_mem_region i side)
  opposite_angle := by
    intro i
    cases i using Fin.lastCases with
    | last =>
        simpa only [rankIncreasedAnchor_last, addedPairAnchor, Bool.false_eq_true,
          ↓reduceIte] using Q.new_opposite_angle
    | cast i =>
        simpa only [rankIncreasedAnchor_castSucc] using Q.old_opposite_angle i
  cross_angle := by
    intro i j hij side₁ side₂
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => exact (hij rfl).elim
        | cast j =>
            simpa only [rankIncreasedAnchor_last, rankIncreasedAnchor_castSucc,
              hyperbolicComparisonAngle_swap Q.point
                (addedPairAnchor x y side₁) (P.anchor j side₂)] using
              Q.new_cross_angle j side₂ side₁
    | cast i =>
        cases j using Fin.lastCases with
        | last =>
            simpa only [rankIncreasedAnchor_last, rankIncreasedAnchor_castSucc] using
              Q.new_cross_angle i side₁ side₂
        | cast j =>
            have hij' : i ≠ j := fun h ↦ hij (congrArg Fin.castSucc h)
            simpa only [rankIncreasedAnchor_castSucc] using Q.old_cross_angle hij' side₁ side₂

@[simp] theorem toPointwisePairedConfiguration_center
    {X : Type*} [MetricSpace X] {m : ℕ} {δ β a A : ℝ}
    {P : PairedPacket X m δ a A} {x y : X}
    (Q : RankIncreasedPacketAt P β x y)
    {Ω O : Set X} (hPO : P.domain ⊆ O) (hPΩ : P.region ⊆ Ω) :
    (Q.toPointwisePairedConfiguration hPO hPΩ).center = Q.point := rfl

@[simp] theorem toPointwisePairedConfiguration_anchor
    {X : Type*} [MetricSpace X] {m : ℕ} {δ β a A : ℝ}
    {P : PairedPacket X m δ a A} {x y : X}
    (Q : RankIncreasedPacketAt P β x y)
    {Ω O : Set X} (hPO : P.domain ⊆ O) (hPΩ : P.region ⊆ Ω) :
    (Q.toPointwisePairedConfiguration hPO hPΩ).anchor = rankIncreasedAnchor P x y := rfl

end RankIncreasedPacketAt

/-- The maximal-rank contradiction needed by AC28, in the exclusion form
consumed by AC27. -/
theorem hasNoRankIncrease_of_no_pointwisePairedConfiguration
    {X : Type*} [MetricSpace X] {m : ℕ} {δ β a A : ℝ}
    (P : PairedPacket X m δ a A) {Ω O : Set X}
    (hPO : P.domain ⊆ O) (hPΩ : P.region ⊆ Ω)
    (hno : ¬Nonempty (PointwisePairedConfiguration X Ω O (m + 1) β)) :
    HasNoRankIncrease P β := by
  intro x y _hx _hy hQ
  obtain ⟨Q⟩ := hQ
  exact hno ⟨Q.toPointwisePairedConfiguration hPO hPΩ⟩

end

end Poincare.Geometrization.Chapter04
