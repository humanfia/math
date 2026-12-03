import Submission.Lib.BR3FiniteCore.Proj

/-!
# Projection configurations from a finite point–label law

Adapted from: here:o103
Written by session x0379 (Mathlib only).  A finite law `π` on incidences,
with a point `pt ω` in the unit square and a slope label `lab ω` with slope
`a (lab ω) ∈ [-1,1]`, gives a `ProjConfig` when:
* the joint law of point and label is at most `K ≤ ρ^(-κ)` times the product of
  its actual marginals (on the support);
* the point law has Frostman dimension `d` and the slope law dimension `s`,
  with constant `ρ^(-κ)`;
* over every label, the projections `y - a x` of the supported points occupy at
  most `ρ^(-(e+κ))` bins of length `ρ`.
This is the finite input of each projection chain test of the paper's Section 7.
-/

namespace Submission.Lib.BR3FiniteCore

open Finset

variable {Ω : Type*} [Fintype Ω]

private theorem sum_image_filter {α : Type*} [DecidableEq α] (π : Ω → ℝ) (f : Ω → α)
    (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ (univ.image f).filter P, ∑ ω ∈ univ.filter (fun ω => f ω = x), π ω =
      ∑ ω ∈ univ.filter (fun ω => P (f ω)), π ω := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun ω => P (f ω)))
    (t := (univ.image f).filter P) (g := f)]
  · refine sum_congr rfl fun x hx => ?_
    simp only [mem_filter] at hx
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨h ▸ hx.2, h⟩
    · intro h; exact h.2
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    simp only [mem_filter, mem_image, mem_univ, true_and]
    exact ⟨⟨ω, rfl⟩, hω⟩

/-- A finite point–label law gives a projection configuration. -/
theorem projConfig_of_law (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (hπ1 : ∑ ω, π ω = 1)
    (pt : Ω → EuclideanSpace ℝ (Fin 2)) (hpt : ∀ ω, |pt ω 0| ≤ 1 ∧ |pt ω 1| ≤ 1)
    (lab : Ω → ℕ) (a : ℕ → ℝ) (ha : ∀ ω, |a (lab ω)| ≤ 1)
    {ρ κ d s e K : ℝ} (hρ : 0 < ρ) (hK : 0 < K) (hKρ : K ≤ ρ ^ (-κ))
    (hpair : ∀ ω, 0 < π ω →
      (∑ ω' ∈ univ.filter (fun ω' => pt ω' = pt ω ∧ lab ω' = lab ω), π ω') ≤
        K * (∑ ω' ∈ univ.filter (fun ω' => pt ω' = pt ω), π ω') *
          (∑ ω' ∈ univ.filter (fun ω' => lab ω' = lab ω), π ω'))
    (hfrostP : ∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ∑ ω ∈ univ.filter (fun ω => dist (pt ω) z ≤ r), π ω ≤ ρ ^ (-κ) * r ^ d)
    (hfrostS : ∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
      ∑ ω ∈ univ.filter (fun ω => |a (lab ω) - t| ≤ r), π ω ≤ ρ ^ (-κ) * r ^ s)
    (hcount : ∀ b : ℕ, (((univ.filter (fun ω => lab ω = b ∧ 0 < π ω)).image
        (fun ω => ⌊(pt ω 1 - a b * pt ω 0) / ρ⌋)).card : ℝ) ≤ ρ ^ (-(e + κ))) :
    Nonempty (ProjConfig ρ κ d s e) := by
  classical
  let μ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ∑ ω ∈ univ.filter (fun ω => pt ω = x), π ω
  let ν : ℕ → ℝ := fun b => ∑ ω ∈ univ.filter (fun ω => lab ω = b), π ω
  let X := univ.image pt
  let B := univ.image lab
  let G := (univ.filter (fun ω => 0 < π ω)).image (fun ω => (pt ω, lab ω))
  have hcnt_nonneg : (0 : ℝ) ≤ ρ ^ (-(e + κ)) := Real.rpow_nonneg hρ.le _
  refine ⟨{
    X := X
    μ := μ
    B := B
    ν := ν
    a := a
    G := G
    M := ⌊ρ ^ (-(e + κ))⌋₊
    points := ?_
    points_sum := ?_
    slopes := ?_
    slopes_sum := ?_
    frostman_points := ?_
    frostman_slopes := ?_
    incidence := ?_
    cover := ?_
    count := Nat.floor_le hcnt_nonneg }⟩
  · intro x hx
    obtain ⟨ω, -, rfl⟩ := mem_image.mp hx
    exact ⟨sum_nonneg fun _ _ => hπ _, hpt ω⟩
  · rw [← hπ1]
    exact sum_fiberwise_of_maps_to (fun ω _ => mem_image_of_mem pt (mem_univ ω)) π
  · intro b hb
    obtain ⟨ω, -, rfl⟩ := mem_image.mp hb
    exact ⟨sum_nonneg fun _ _ => hπ _, ha ω⟩
  · rw [← hπ1]
    exact sum_fiberwise_of_maps_to (fun ω _ => mem_image_of_mem lab (mem_univ ω)) π
  · intro z r h1 h2
    rw [sum_image_filter π pt (fun x => dist x z ≤ r)]
    exact hfrostP z r h1 h2
  · intro t r h1 h2
    rw [sum_image_filter π lab (fun b => |a b - t| ≤ r)]
    exact hfrostS t r h1 h2
  · -- incidence mass from the pair comparison
    have hGsub : G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B) = G := by
      refine filter_true_of_mem fun p hp => ?_
      obtain ⟨ω, -, rfl⟩ := mem_image.mp hp
      exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
    rw [hGsub]
    have hone : (1 : ℝ) ≤ K * ∑ p ∈ G, μ p.1 * ν p.2 := by
      calc (1 : ℝ) = ∑ ω, π ω := hπ1.symm
        _ = ∑ ω ∈ univ.filter (fun ω => 0 < π ω), π ω := by
          rw [sum_filter]
          refine sum_congr rfl fun ω _ => ?_
          split_ifs with h
          · rfl
          · exact le_antisymm (not_lt.mp h) (hπ ω)
        _ = ∑ p ∈ G, ∑ ω ∈ (univ.filter (fun ω => 0 < π ω)).filter
              (fun ω => (pt ω, lab ω) = p), π ω :=
          (sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem _ hω) _).symm
        _ ≤ ∑ p ∈ G, K * (μ p.1 * ν p.2) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨ω, hω, rfl⟩ := mem_image.mp hp
          simp only [mem_filter, mem_univ, true_and] at hω
          have h := hpair ω hω
          refine le_trans ?_ (h.trans (le_of_eq (by ring)))
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hπ _)
          intro ω' hω'
          simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω' ⊢
          exact hω'.2
        _ = K * ∑ p ∈ G, μ p.1 * ν p.2 := by rw [mul_sum]
    have hκ : ρ ^ κ * K ≤ 1 := by
      calc ρ ^ κ * K ≤ ρ ^ κ * ρ ^ (-κ) := mul_le_mul_of_nonneg_left hKρ (Real.rpow_nonneg hρ.le _)
        _ = 1 := by rw [← Real.rpow_add hρ]; simp
    have hpos : 0 ≤ ∑ p ∈ G, μ p.1 * ν p.2 :=
      sum_nonneg fun p _ => mul_nonneg (sum_nonneg fun _ _ => hπ _) (sum_nonneg fun _ _ => hπ _)
    nlinarith
  · -- covers by the floor bins of each label
    intro b _
    let F := (univ.filter (fun ω => lab ω = b ∧ 0 < π ω)).image
      (fun ω => ⌊(pt ω 1 - a b * pt ω 0) / ρ⌋)
    refine ⟨F.image (fun k : ℤ => ρ * k), ?_, ?_⟩
    · refine (card_image_le).trans ?_
      exact Nat.le_floor (hcount b)
    · intro x _ hxG
      obtain ⟨ω, hω, hωx⟩ := mem_image.mp hxG
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω hωx
      obtain ⟨rfl, rfl⟩ := hωx
      refine ⟨ρ * ⌊(pt ω 1 - a (lab ω) * pt ω 0) / ρ⌋, ?_, ?_⟩
      · exact mem_image_of_mem _ (mem_image.mpr ⟨ω, by simp [hω], rfl⟩)
      · set y := pt ω 1 - a (lab ω) * pt ω 0
        have h1 := Int.floor_le (y / ρ)
        have h2 := Int.lt_floor_add_one (y / ρ)
        have e1 : ρ * (y / ρ) = y := by field_simp
        rw [abs_le]
        constructor
        · nlinarith
        · nlinarith

end Submission.Lib.BR3FiniteCore
