import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasData
import Submission.Obl.k4_finite_affine_parent_sources.ActiveLabels

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Obl.k4_finite_forest_width_selection

noncomputable section

namespace OriginalPathBridge

/-- The unchanged original data in the accepted full path certificate. -/
def path {W C : ℕ} (r : ℕ → ℝ) (T : ℕ → ℕ) (nw : ℕ → ℝ) (κ : ℝ)
    (lev j : Fin C → ℕ) (par : Fin C → Fin C) (γ : Fin C → Fin W)
    (c u : Fin C → P2) (Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ)
    (R : Fin C → Po) (A : Fin C → Set Ln) (F : Fin C → Set Ev)
    (lst : ℕ → Fin W → Ob → Finset (Fin C)) :
    Submission.Obl.k4_finite_affine_parent_sources.PathData W where
  r := r
  T := T
  nw := nw
  κ := κ
  C := C
  lev := lev
  par := par
  world := γ
  bin := j
  center := c
  velocity := u
  frame := Q
  test := R
  assigned := A
  counted := F
  lists := lst

theorem valid {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {f : ℝ → ℝ} {κ₁ : ℝ}
    {m : ℕ} {s : ℕ → ℝ} {δ₀ σ κ : ℝ} {Mp Dp C : ℕ}
    {r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ}
    {lev j : Fin C → ℕ} {par : Fin C → Fin C} {γ : Fin C → Fin W}
    {c u : Fin C → P2} {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst) :
    (path r T nw κ lev j par γ c u Q R A F lst).Valid
      0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ := hpath

end OriginalPathBridge

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- Positive actual overlap fixes the original ancestor of the entire fine
packet, rather than just the ancestor of a selected incidence. -/
theorem AtlasData.Valid.original_ancestor_of_positive_overlap
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (a : Fin d.C₂) (b : Fin C) (hi : d.i ≤ lev b) (hw : γ b = γ (d.Χ a))
    (Source : Set Ev) (hSF : Source ⊆ d.F₂ a ∩ F b)
    (hmass : ((ν (γ b)).prod volume) Source ≠ 0) :
    forestAncestor lev par b d.i = d.Χ a := by
  let p := OriginalPathBridge.path r T nw κ lev j par γ c u Q R A F lst
  have hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ := OriginalPathBridge.valid hpath
  have hchart := hd.2.2.2.2.2.2.2.2.1 a
  have hlevOld : lev (d.Χ a) = d.i := hchart.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hFa,_⟩ := hchart.2.1
  let start := (j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i
  let stop := ((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i
  have htime (z : Ev) (hz : z ∈ Source) : z.2 ∈ Icc start stop :=
    (hFa z (hSF hz).1).2.2.1
  have htrim : ((ν (γ b)).prod volume) (Source ∩ {z | z.2 ∈ Ioo start stop}) ≠ 0 := by
    rw [Submission.Obl.k4_fixed_menu_density_pruning.measure_trim_to_interior
      (ν (γ b)) Source start stop htime]
    exact hmass
  obtain ⟨z,hzS,hzt⟩ := nonempty_of_measure_ne_zero htrim
  have hzA : z.1 ∈ A (d.Χ a) := hchart.2.2.1 (hFa z (hSF hzS).1).2.1
  have hanc := hp.ancestor_eq_of_interior (b := b) (old := d.Χ a)
    (by simpa only [p, OriginalPathBridge.path, hlevOld] using hi) hw (hSF hzS).2 hzA
    (by simpa only [p, OriginalPathBridge.path, hlevOld, start, stop, Set.mem_setOf_eq] using hzt)
  simpa only [p, OriginalPathBridge.path, hlevOld] using hanc

/-- The whole original assignment, counted packet and time block inherit
the same old original parent once a positive overlap identifies its ancestor. -/
theorem AtlasData.Valid.whole_original_packet_in_parent
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (a : Fin d.C₂) (b : Fin C) (hi : d.i ≤ lev b) (hw : γ b = γ (d.Χ a))
    (Source : Set Ev) (hSF : Source ⊆ d.F₂ a ∩ F b)
    (hmass : ((ν (γ b)).prod volume) Source ≠ 0) :
    A b ⊆ A (d.Χ a) ∧ F b ⊆ F (d.Χ a) ∧
      Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b)) ⊆
        Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i) (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) := by
  let p := OriginalPathBridge.path r T nw κ lev j par γ c u Q R A F lst
  have hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ := OriginalPathBridge.valid hpath
  have hanc := hd.original_ancestor_of_positive_overlap hpath a b hi hw Source hSF hmass
  have hA := hp.ancestor_assignment_subset b d.i hi
  have hF := (hp.ancestor b d.i hi).2.2
  have hT := hp.ancestor_time_subset b d.i hi
  change A b ⊆ A (forestAncestor lev par b d.i) at hA
  change F b ⊆ F (forestAncestor lev par b d.i) at hF
  change Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b)) ⊆
    Icc ((j (forestAncestor lev par b d.i) : ℝ)/(2 : ℝ)^T d.i)
      (((j (forestAncestor lev par b d.i) : ℝ)+1)/(2 : ℝ)^T d.i) at hT
  rw [hanc] at hA hF hT
  exact ⟨hA,hF,hT⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
