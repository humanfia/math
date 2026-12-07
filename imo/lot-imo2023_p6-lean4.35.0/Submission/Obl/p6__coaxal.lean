import Mathlib
import ChallengeDeps
import Submission.Obl.p6coaxal__similarity
import Submission.Obl.p6coaxal__transfer
import Submission.Obl.p6coaxal__coordinates
import Submission.Obl.p6coaxal__angle
import Submission.Obl.p6coaxal__circles
import Submission.Obl.p6coaxal__radical
set_option linter.unusedVariables false

/-!
# `Submission.p6.coaxal`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p6__coaxal`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p6__coaxal/`
belong to this obligation.

This file is the glue of the split of o002 into the six children
`Submission.p6coaxal.similarity`, `.transfer`, `.coordinates`, `.angle`, `.circles`,
`.radical`; see `.lot/notes/` for the prose proof.
-/

namespace Submission

theorem p6.coaxal : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C A₁ B₁ C₁ A₂ B₂ C₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (equilateral_ABC : (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).Equilateral) (A₁_mem_interior_ABC : A₁ ∈ (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (B₁_mem_interior_ABC : B₁ ∈ (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (C₁_mem_interior_ABC : C₁ ∈ (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (BA₁_eq_A₁C : dist B A₁ = dist A₁ C) (CB₁_eq_B₁A : dist C B₁ = dist B₁ A) (AC₁_eq_C₁B : dist A C₁ = dist C₁ B) (angle_BA₁C_add_angle_CB₁A_add_angle_AC₁B : EuclideanGeometry.angle B A₁ C + EuclideanGeometry.angle C B₁ A + EuclideanGeometry.angle A C₁ B = 8 / 3 * Real.pi) (A₂_mem_inf_BC₁_CB₁ : A₂ ∈ affineSpan ℝ ({B, C₁} : Set P) ⊓ affineSpan ℝ ({C, B₁} : Set P)) (B₂_mem_inf_CA₁_AC₁ : B₂ ∈ affineSpan ℝ ({C, A₁} : Set P) ⊓ affineSpan ℝ ({A, C₁} : Set P)) (C₂_mem_inf_AB₁_BA₁ : C₂ ∈ affineSpan ℝ ({A, B₁} : Set P) ⊓ affineSpan ℝ ({B, A₁} : Set P)) (affineIndependent_A₁B₁C₁ : AffineIndependent ℝ ![A₁, B₁, C₁]) (scalene_A₁B₁C₁ : (⟨![A₁, B₁, C₁], affineIndependent_A₁B₁C₁⟩ : Affine.Triangle ℝ P).Scalene) (hA : AffineIndependent ℝ ![A, A₁, A₂]) (hB : AffineIndependent ℝ ![B, B₁, B₂]) (hC : AffineIndependent ℝ ![C, C₁, C₂]) (X : P), X ∈ (⟨![A, A₁, A₂], hA⟩ : Affine.Triangle ℝ P).circumsphere → X ∈ (⟨![B, B₁, B₂], hB⟩ : Affine.Triangle ℝ P).circumsphere → X ∈ (⟨![C, C₁, C₂], hC⟩ : Affine.Triangle ℝ P).circumsphere := by
  intro V P h1 h2 h3 h4 h5 A B C A₁ B₁ C₁ A₂ B₂ C₂ hABC heq hAi hBi hCi hBA hCB hAC hAng hA₂ hB₂ hC₂ hInd hSc hA hB hC X hXA hXB
  obtain ⟨f, c, hc, hf, hfA, hfB, hfC⟩ := Submission.p6coaxal.similarity A B C hABC heq
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hrp, hfA₁, hfB₁, hfC₁, hfA₂, hfB₂, hfC₂⟩ :=
    Submission.p6coaxal.coordinates A B C A₁ B₁ C₁ A₂ B₂ C₂ hABC hAi hBi hCi hBA hCB hAC hA₂ hB₂ hC₂ hInd hSc f c hc hf hfA hfB hfC
  have hang := (Submission.p6coaxal.transfer f c hc hf).1
  have hm : EuclideanGeometry.angle (f B) (f A₁) (f C) +
      EuclideanGeometry.angle (f C) (f B₁) (f A) +
      EuclideanGeometry.angle (f A) (f C₁) (f B) = 8 / 3 * Real.pi := by
    rw [hang B A₁ C, hang C B₁ A, hang A C₁ B]
    exact hAng
  have hm2 : EuclideanGeometry.angle (Complex.exp ((2 * Real.pi / 3) * Complex.I)) (p : Complex) ((Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2) +
      EuclideanGeometry.angle ((Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2) ((q : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I))) 1 +
      EuclideanGeometry.angle 1 ((r : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2) (Complex.exp ((2 * Real.pi / 3) * Complex.I)) = 8 / 3 * Real.pi := by
    rw [hfB, hfA₁, hfC, hfB₁, hfA, hfC₁] at hm
    exact hm
  have hpqr : p * q * r = p + q + r + 1 :=
    Submission.p6coaxal.angle p q r hp hq hr hm2
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : dist (f x) (f y) = 0 := by rw [hxy, dist_self]
    rw [hf x y] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (ne_of_gt hc)
    · exact dist_eq_zero.mp h
  have eA' : (⇑f ∘ ![A, A₁, A₂]) = ![f A, f A₁, f A₂] := by
    funext i; fin_cases i <;> rfl
  have eB' : (⇑f ∘ ![B, B₁, B₂]) = ![f B, f B₁, f B₂] := by
    funext i; fin_cases i <;> rfl
  have eC' : (⇑f ∘ ![C, C₁, C₂]) = ![f C, f C₁, f C₂] := by
    funext i; fin_cases i <;> rfl
  have eA : (⇑f ∘ ![A, A₁, A₂]) = ![1, (p : Complex), (((-(r * (1 - q)) / (1 - q * r) : ℝ) : ℂ) + (((q - r) / (1 - q * r) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))] := by
    funext i; fin_cases i <;> simp [hfA, hfA₁, hfA₂]
  have eB : (⇑f ∘ ![B, B₁, B₂]) = ![(Complex.exp ((2 * Real.pi / 3) * Complex.I)), (q : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)), ((((p - r) / (1 - p * r) : ℝ) : ℂ) + ((-(r * (1 - p)) / (1 - p * r) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))] := by
    funext i; fin_cases i <;> simp [hfB, hfB₁, hfB₂]
  have eC : (⇑f ∘ ![C, C₁, C₂]) = ![(Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (r : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (((p * (1 - q) / (1 - p * q) : ℝ) : ℂ) + ((q * (1 - p) / (1 - p * q) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))] := by
    funext i; fin_cases i <;> simp [hfC, hfC₁, hfC₂]
  have hAcomp : AffineIndependent ℝ (⇑f ∘ ![A, A₁, A₂]) := hA.map' f hinj
  have hBcomp : AffineIndependent ℝ (⇑f ∘ ![B, B₁, B₂]) := hB.map' f hinj
  have hCcomp : AffineIndependent ℝ (⇑f ∘ ![C, C₁, C₂]) := hC.map' f hinj
  have hA' : AffineIndependent ℝ ![f A, f A₁, f A₂] := eA' ▸ hAcomp
  have hB' : AffineIndependent ℝ ![f B, f B₁, f B₂] := eB' ▸ hBcomp
  have hC' : AffineIndependent ℝ ![f C, f C₁, f C₂] := eC' ▸ hCcomp
  have hA'' : AffineIndependent ℝ ![1, (p : Complex), (((-(r * (1 - q)) / (1 - q * r) : ℝ) : ℂ) + (((q - r) / (1 - q * r) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))] := eA ▸ hAcomp
  have hB'' : AffineIndependent ℝ ![(Complex.exp ((2 * Real.pi / 3) * Complex.I)), (q : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)), ((((p - r) / (1 - p * r) : ℝ) : ℂ) + ((-(r * (1 - p)) / (1 - p * r) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))] := eB ▸ hBcomp
  have hC'' : AffineIndependent ℝ ![(Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (r : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (((p * (1 - q) / (1 - p * q) : ℝ) : ℂ) + ((q * (1 - p) / (1 - p * q) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))] := eC ▸ hCcomp
  have hXA' : f X ∈ (⟨![f A, f A₁, f A₂], hA'⟩ : Affine.Triangle ℝ Complex).circumsphere :=
    ((Submission.p6coaxal.transfer f c hc hf).2 A A₁ A₂ hA hA' X).mp hXA
  have hXB' : f X ∈ (⟨![f B, f B₁, f B₂], hB'⟩ : Affine.Triangle ℝ Complex).circumsphere :=
    ((Submission.p6coaxal.transfer f c hc hf).2 B B₁ B₂ hB hB' X).mp hXB
  have hsimpA : (⟨![f A, f A₁, f A₂], hA'⟩ : Affine.Triangle ℝ Complex) =
      (⟨![1, (p : Complex), (((-(r * (1 - q)) / (1 - q * r) : ℝ) : ℂ) + (((q - r) / (1 - q * r) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))], hA''⟩ : Affine.Triangle ℝ Complex) := by
    ext i; fin_cases i <;> simp [hfA, hfA₁, hfA₂]
  have hsimpB : (⟨![f B, f B₁, f B₂], hB'⟩ : Affine.Triangle ℝ Complex) =
      (⟨![(Complex.exp ((2 * Real.pi / 3) * Complex.I)), (q : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)), ((((p - r) / (1 - p * r) : ℝ) : ℂ) + ((-(r * (1 - p)) / (1 - p * r) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))], hB''⟩ : Affine.Triangle ℝ Complex) := by
    ext i; fin_cases i <;> simp [hfB, hfB₁, hfB₂]
  have hsimpC : (⟨![f C, f C₁, f C₂], hC'⟩ : Affine.Triangle ℝ Complex) =
      (⟨![(Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (r : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (((p * (1 - q) / (1 - p * q) : ℝ) : ℂ) + ((q * (1 - p) / (1 - p * q) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))], hC''⟩ : Affine.Triangle ℝ Complex) := by
    ext i; fin_cases i <;> simp [hfC, hfC₁, hfC₂]
  have hXA'' : f X ∈ (⟨![1, (p : Complex), (((-(r * (1 - q)) / (1 - q * r) : ℝ) : ℂ) + (((q - r) / (1 - q * r) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))], hA''⟩ : Affine.Triangle ℝ Complex).circumsphere := by
    rw [← hsimpA]; exact hXA'
  have hXB'' : f X ∈ (⟨![(Complex.exp ((2 * Real.pi / 3) * Complex.I)), (q : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)), ((((p - r) / (1 - p * r) : ℝ) : ℂ) + ((-(r * (1 - p)) / (1 - p * r) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))], hB''⟩ : Affine.Triangle ℝ Complex).circumsphere := by
    rw [← hsimpB]; exact hXB'
  have e1 : ((((f X).re + (f X).im / Real.sqrt 3)) ^ 2 - (((f X).re + (f X).im / Real.sqrt 3)) * ((2 * (f X).im / Real.sqrt 3)) + ((2 * (f X).im / Real.sqrt 3)) ^ 2 + (-(1 + p)) * (((f X).re + (f X).im / Real.sqrt 3)) + ((((1 + p) * (-(r * (1 - q)) / (1 - q * r)) - p - ((-(r * (1 - q)) / (1 - q * r)) ^ 2 - (-(r * (1 - q)) / (1 - q * r)) * ((q - r) / (1 - q * r)) + ((q - r) / (1 - q * r)) ^ 2)) / ((q - r) / (1 - q * r)))) * ((2 * (f X).im / Real.sqrt 3)) + (p) = 0) := ((Submission.p6coaxal.circles p q r hp hq hr).1 hA'' (f X)).mp hXA''
  have e2 : ((((f X).re + (f X).im / Real.sqrt 3)) ^ 2 - (((f X).re + (f X).im / Real.sqrt 3)) * ((2 * (f X).im / Real.sqrt 3)) + ((2 * (f X).im / Real.sqrt 3)) ^ 2 + ((((1 + q) * (-(r * (1 - p)) / (1 - p * r)) - q - (((p - r) / (1 - p * r)) ^ 2 - ((p - r) / (1 - p * r)) * (-(r * (1 - p)) / (1 - p * r)) + (-(r * (1 - p)) / (1 - p * r)) ^ 2)) / ((p - r) / (1 - p * r)))) * (((f X).re + (f X).im / Real.sqrt 3)) + (-(1 + q)) * ((2 * (f X).im / Real.sqrt 3)) + (q) = 0) := ((Submission.p6coaxal.circles p q r hp hq hr).2.1 hB'' (f X)).mp hXB''
  have e3 : ((((f X).re + (f X).im / Real.sqrt 3)) ^ 2 - (((f X).re + (f X).im / Real.sqrt 3)) * ((2 * (f X).im / Real.sqrt 3)) + ((2 * (f X).im / Real.sqrt 3)) ^ 2 + (((-r - (1 + r) * (q * (1 - p) / (1 - p * q)) - ((p * (1 - q) / (1 - p * q)) ^ 2 - (p * (1 - q) / (1 - p * q)) * (q * (1 - p) / (1 - p * q)) + (q * (1 - p) / (1 - p * q)) ^ 2)) / (p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q)))) * (((f X).re + (f X).im / Real.sqrt 3)) + ((1 + r - ((-r - (1 + r) * (q * (1 - p) / (1 - p * q)) - ((p * (1 - q) / (1 - p * q)) ^ 2 - (p * (1 - q) / (1 - p * q)) * (q * (1 - p) / (1 - p * q)) + (q * (1 - p) / (1 - p * q)) ^ 2)) / (p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q))))) * ((2 * (f X).im / Real.sqrt 3)) + (r) = 0) :=
    Submission.p6coaxal.radical p q r hp hq hr hpq (Ne.symm hrp) hqr hpqr ((f X).re + (f X).im / Real.sqrt 3) (2 * (f X).im / Real.sqrt 3) e1 e2
  have hXC'' : f X ∈ (⟨![(Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (r : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2, (((p * (1 - q) / (1 - p * q) : ℝ) : ℂ) + ((q * (1 - p) / (1 - p * q) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / 3) * Complex.I))], hC''⟩ : Affine.Triangle ℝ Complex).circumsphere :=
    ((Submission.p6coaxal.circles p q r hp hq hr).2.2 hC'' (f X)).mpr e3
  have hXC' : f X ∈ (⟨![f C, f C₁, f C₂], hC'⟩ : Affine.Triangle ℝ Complex).circumsphere := by
    rw [hsimpC]; exact hXC''
  exact ((Submission.p6coaxal.transfer f c hc hf).2 C C₁ C₂ hC hC' X).mpr hXC'

end Submission
