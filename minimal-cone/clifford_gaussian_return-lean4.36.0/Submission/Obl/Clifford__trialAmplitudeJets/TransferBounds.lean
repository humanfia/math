import Submission.Obl.Clifford__trialAmplitudeJets.TransferField

/-! # Bounds for the analytic fields

The same calculation works on the complex balls with all directions, and at
the real centers with directions in the real plane. These two collections
of directions are stable under the inverse matrix and its derivative.
-/

open Set Metric
open scoped ContDiff
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb)
open Submission.Lib.CliffordHessianBoxes (Kc M D R R₁ R₂ C E first second height budgets)
open Submission.Lib.CliffordBernsteinFit (Data)
open Submission.Lib.CliffordJetTransport (band)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialAmplitudeJets.Transfer

structure Bounds (P : Space → ℂ) (z : Space) (S : Set Space) (f g l : ℝ) : Prop where
  reg : Regular z.1
  ng : 0 ≤ g
  nl : 0 ≤ l
  value : ‖P z‖ ≤ f
  diff : ∀ v ∈ S, ‖fderiv ℂ P z v‖ ≤ g * ‖v‖
  diff₂ : ∀ u ∈ S, ∀ v ∈ S, ‖fderiv ℂ (fderiv ℂ P) z u v‖ ≤ l * ‖u‖ * ‖v‖
  keep : ∀ v ∈ S, Y z v ∈ S
  keep₁ : ∀ u ∈ S, ∀ v ∈ S, Y₁ z u v ∈ S

variable {P : Space → ℂ} {z u v : Space} {p : Plane}
  {S : Set Space} {f g l : ℝ}

theorem norm_emb (v : Plane) : ‖emb v‖ = ‖v‖ := by
  change ‖((v.1:ℂ),(v.2:ℂ))‖ = ‖v‖
  simp only [Prod.norm_def,Complex.norm_real]

theorem complex_bounds (d : Data P) (hp : p ∈ band)
    (hz : z ∈ closedBall (emb p) (3/2000)) : Bounds P z univ 6 14 500 := by
  obtain ⟨h₀,h₁,h₂⟩ := d.in_complex hp hz
  refine ⟨regular hp hz, by norm_num, by norm_num,h₀,?_,?_,
    fun _ _ => mem_univ _,fun _ _ _ _ => mem_univ _⟩
  · intro w _
    exact ((fderiv ℂ P z).le_opNorm w).trans (by gcongr)
  · intro w _ y _
    refine ((fderiv ℂ (fderiv ℂ P) z w).le_opNorm y).trans ?_
    gcongr
    exact ((fderiv ℂ (fderiv ℂ P) z).le_opNorm w).trans (by gcongr)

theorem real_bounds (d : Data P) (hp : p ∈ band) :
    Bounds P (emb p) (range emb) (16/5) (11/2) 90 := by
  obtain ⟨h₀,h₁,h₂⟩ := d.in_real hp
  refine ⟨regular hp (mem_closedBall_self (by norm_num)), by norm_num, by norm_num,
    h₀.trans (by norm_num),?_,?_,?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    rw [norm_emb]
    exact (h₁ w).trans (by gcongr; norm_num)
  · rintro _ ⟨w,rfl⟩ _ ⟨y,rfl⟩
    rw [norm_emb,norm_emb]
    exact h₂ w y
  · rintro _ ⟨w,rfl⟩
    exact ⟨_,(Y_real p w).symm⟩
  · rintro _ ⟨w,rfl⟩ _ ⟨y,rfl⟩
    exact Y₁_real p w y

namespace Bounds
variable (b : Bounds P z S f g l)
include b

theorem B_size : ‖B P z‖ ≤ R z * f := by
  rw [B,norm_mul,root_size b.reg]
  exact mul_le_mul_of_nonneg_left b.value (Real.sqrt_nonneg _)

theorem B₁_size (hv : v ∈ S) : ‖B₁ P z v‖ ≤ C z f g * ‖v‖ := by
  delta B₁
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ ‖root z.1‖*(g*‖v‖) + ‖root₁ z.1‖*‖v‖*f := by
      have := b.value
      have := b.diff v hv
      gcongr
      exact norm_fst_le v
    _ = _ := by rw [root_size b.reg,root₁_size b.reg]; delta C; ring

theorem B₂_size (hu : u ∈ S) (hv : v ∈ S) : ‖B₂ P z u v‖ ≤ E z f g l * ‖u‖ * ‖v‖ := by
  have hs (x y w t : ℂ) : ‖x+y+w+t‖ ≤ ‖x‖+‖y‖+‖w‖+‖t‖ := by
    exact (norm_add_le ..).trans (add_le_add_left
      ((norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)) _)
  delta B₂
  refine (hs ..).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ ‖root z.1‖*(l*‖u‖*‖v‖) + ‖root₁ z.1‖*‖u‖*(g*‖v‖) +
        ‖root₁ z.1‖*‖v‖*(g*‖u‖) + R₂ z*‖u‖*‖v‖*f := by
      have hg := b.ng
      have hl := b.nl
      have hf := b.value
      have hv' := b.diff v hv
      have hu' := b.diff u hu
      have huv := b.diff₂ u hu v hv
      have hv'' := norm_fst_le v
      have hu'' := norm_fst_le u
      have ht := root₂_size b.reg
      have ht' := (norm_nonneg _).trans ht
      gcongr
    _ = _ := by rw [root_size b.reg,root₁_size b.reg]; delta E; ring

theorem A₁_size (hv : v ∈ S) : ‖A₁ P v z‖ ≤ first z f g * ‖v‖ := by
  have hf := (norm_nonneg _).trans b.value
  have hg := b.ng
  have hc : 0 ≤ C z f g := by delta C R₁ R; positivity
  delta first
  rw [mul_assoc]
  exact (b.B₁_size (b.keep v hv)).trans (mul_le_mul_of_nonneg_left (Y_size z v) hc)

theorem A₂_size (d : Data P) (hu : u ∈ S) (hv : v ∈ S) :
    ‖A₂ P u v z‖ ≤ second z f g l * ‖u‖ * ‖v‖ := by
  have hf := (norm_nonneg _).trans b.value
  have hg := b.ng
  have hl := b.nl
  have hc : 0 ≤ C z f g := by delta C R₁ R; positivity
  have he : 0 ≤ E z f g l := by delta E R₂ R₁ R; positivity
  have hm : 0 ≤ M z := by delta M; positivity
  have hd : 0 ≤ D z := by delta D; dsimp; positivity
  rw [A₂_eq d b.reg]
  refine (norm_add_le ..).trans ((add_le_add (b.B₂_size (b.keep u hu) (b.keep v hv))
    (b.B₁_size (b.keep₁ _ (b.keep u hu) _ hv))).trans ?_)
  calc
    _ ≤ E z f g l * (M z * ‖u‖) * (M z * ‖v‖) +
        C z f g * (D z * (M z * ‖u‖) * ‖v‖) := by
      have hs := Y₁_size z (Y z u) v
      have hu' := Y_size z u
      have hv' := Y_size z v
      have h₁ : ‖Y₁ z (Y z u) v‖ ≤ D z * (M z * ‖u‖) * ‖v‖ := hs.trans (by gcongr)
      gcongr
    _ = _ := by delta second; ring

theorem T₂_size (d : Data P) (hu : u ∈ S) (hv : v ∈ S) :
    ‖T₂ P u v z‖ ≤ height z f g l * ‖u‖ * ‖v‖ := by
  have h₁ := b.A₁_size hu
  have h₂ := b.A₁_size hv
  have h₃ := b.A₂_size d hu hv
  have h₄ := norm_snd_le u
  have h₅ := norm_snd_le v
  delta T₂
  refine (norm_add_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
  simp only [norm_mul,norm_div]
  calc
    _ ≤ ‖u‖*(first z f g*‖v‖) + ‖v‖*(first z f g*‖u‖) +
        ‖z.2‖/‖Kc z.1‖*(second z f g l*‖u‖*‖v‖) := by gcongr
    _ = _ := by delta height; ring

end Bounds
end Submission.Obl.Clifford__trialAmplitudeJets.Transfer
