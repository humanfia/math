import Submission.Obl.k4_profile_adapted_degree_reduction.ChartFrameBounds
import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasData

/-!
# Reading chart data off the frozen path and atlas (x1100)

Named projections of the frozen `Ψ` and `AtlasData.Valid` conjunctions used by the original return:
chart determinants, chart sums, the chart bound along assigned lines, the incidence support and
the determinant floors.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

section Path

variable {Nk L κ₁ δ₀ σ κ : ℝ} {W m Mp Dp C : ℕ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {f : ℝ → ℝ}
    {s r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ}
    {lev : Fin C → ℕ} {par : Fin C → Fin C} {γ : Fin C → Fin W}
    {j : Fin C → ℕ} {c u : Fin C → P2} {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

theorem path_det_ne
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (b : Fin C) : (Q b).det ≠ 0 :=
  (hpath.2.2.2.2.2.2.2 b).2.2.1

theorem path_absSum
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (b : Fin C) : absSum (Q b) ≤ κ / (2 : ℝ)^T (lev b) :=
  (hpath.2.2.2.2.2.2.2 b).2.2.2.2.2.1

theorem path_line_chart
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (b : Fin C) {l : Ln} (hl : l ∈ A b) {t : ℝ}
    (ht : t ∈ Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b))) :
    ‖Matrix.toEuclideanLin (Q b)⁻¹ (y l t - c b - t • u b)‖ ≤ κ := by
  obtain ⟨_, _, hch⟩ := hpath.2.2.2.2.2.2.2 b
  obtain ⟨_, _, _, _, _, _, _, _, _, hlines, _⟩ := hch
  exact ((hlines l hl).2.2 t ht).1

theorem path_det_lower
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (b : Fin C) :
    Nk^(-(nw (lev b)+δ₀*L)) ≤ |Matrix.det (Q b)| * (4 : ℝ)^T (lev b) := by
  obtain ⟨_, _, hch⟩ := hpath.2.2.2.2.2.2.2 b
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hex⟩ := hch
  exact hex.2.2.1

end Path

section Atlas

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

theorem atlas_lev
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (b : Fin d.C₂) : lev (d.Χ b) = d.i :=
  (hd.2.2.2.2.2.2.2.2.1 b).1

theorem atlas_det_ne
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (b : Fin d.C₂) : (d.Q₂ b).det ≠ 0 :=
  (hd.2.2.2.2.2.2.2.2.1 b).2.1.1

theorem atlas_absSum
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (b : Fin d.C₂) : absSum (d.Q₂ b) ≤ Nk^α / (2 : ℝ)^T d.i :=
  (hd.2.2.2.2.2.2.2.2.1 b).2.1.2.2.2.1

theorem atlas_line_chart
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (b : Fin d.C₂) {l : Ln} (hl : l ∈ d.A₂ b) {t : ℝ}
    (ht : t ∈ Icc ((j (d.Χ b) : ℝ)/(2 : ℝ)^T d.i) (((j (d.Χ b) : ℝ)+1)/(2 : ℝ)^T d.i)) :
    ‖Matrix.toEuclideanLin (d.Q₂ b)⁻¹ (y l t - d.c₂ b - t • d.u₂ b)‖ ≤ Nk^α := by
  obtain ⟨_, hch, _⟩ := hd.2.2.2.2.2.2.2.2.1 b
  obtain ⟨_, _, _, _, _, _, _, _, _, hlines, _⟩ := hch
  exact ((hlines l hl).2.2 t ht).1

theorem atlas_incidence
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (b : Fin d.C₂) {p : Ev} (hp : p ∈ d.F₂ b) :
    p ∈ E (γ (d.Χ b)) ∧ p.1 ∈ d.A₂ b ∧
      p.2 ∈ Icc ((j (d.Χ b) : ℝ)/(2 : ℝ)^T d.i) (((j (d.Χ b) : ℝ)+1)/(2 : ℝ)^T d.i) := by
  obtain ⟨_, hch, _⟩ := hd.2.2.2.2.2.2.2.2.1 b
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hF, _⟩ := hch
  obtain ⟨h1, h2, h3, _⟩ := hF p hp
  exact ⟨h1, h2, h3⟩

theorem atlas_A₂_sub
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (b : Fin d.C₂) : d.A₂ b ⊆ A (d.Χ b) :=
  (hd.2.2.2.2.2.2.2.2.1 b).2.2.1

theorem atlas_F₂_sub
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (b : Fin d.C₂) : d.F₂ b ⊆ F (d.Χ b) :=
  (hd.2.2.2.2.2.2.2.2.1 b).2.2.2.1

theorem atlas_det_lower
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (b : Fin d.C₂) :
    Nk^(-(nw d.i+d.β*L+α)) ≤ |Matrix.det (d.Q₂ b)| * (4 : ℝ)^T d.i :=
  (hd.2.2.2.2.2.2.2.2.1 b).2.2.2.2.1

end Atlas

end

end Submission.Obl.k4_profile_adapted_degree_reduction
