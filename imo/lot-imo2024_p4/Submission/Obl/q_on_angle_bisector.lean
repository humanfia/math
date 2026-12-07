import Mathlib
import ChallengeDeps
import Submission.Obl.incenter_barycentric
set_option linter.unusedVariables false

/-!
# `Submission.q_on_angle_bisector`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.q_on_angle_bisector`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/q_on_angle_bisector/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace Real

namespace Submission.Obl.q_on_angle_bisector

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace Pt] [NormedAddTorsor V Pt]

/-- The difference vectors from the first vertex of an affinely independent
triangle are linearly independent. -/
lemma linearIndependent_vsub_of_affineIndependent {A B C : Pt}
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] 0).mp hABC
  let e : Fin 2 → {x : Fin 3 // x ≠ 0} := ![⟨1, by decide⟩, ⟨2, by decide⟩]
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e]
  have h2 := h.comp e he
  have hev : ((fun i : {x : Fin 3 // x ≠ 0} => ![A, B, C] (i : Fin 3) -ᵥ ![A, B, C] 0) ∘ e)
      = ![B -ᵥ A, C -ᵥ A] := by
    funext i
    fin_cases i <;> simp [e]
  rwa [hev] at h2

end Submission.Obl.q_on_angle_bisector

open Submission.Obl.q_on_angle_bisector

theorem Submission.q_on_angle_bisector : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (A B C I Q : Pt) (hABC : AffineIndependent ℝ ![A, B, C]), (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).incenter = I → Q ∈ line[ℝ, B, C] → Q ∈ line[ℝ, A, I] → Q -ᵥ A = ((dist B C + dist C A + dist A B) / (dist C A + dist A B)) • (I -ᵥ A) := by
  intro V Pt _ _ _ _ _ A B C I Q hABC hincenter hQBC hQAI
  -- Step 1 of the parent proof: the barycentric formula for the incenter.
  obtain ⟨hbary, -⟩ := Submission.incenter_barycentric A B C I hABC hincenter
  -- The vertices are pairwise distinct, so the side lengths are positive.
  have hinj : Function.Injective ![A, B, C] := hABC.injective
  have hAB : A ≠ B := by
    have h := hinj.ne (show (0 : Fin 3) ≠ 1 by decide)
    simpa using h
  have hAC : A ≠ C := by
    have h := hinj.ne (show (0 : Fin 3) ≠ 2 by decide)
    simpa using h
  have hBC : B ≠ C := by
    have h := hinj.ne (show (1 : Fin 3) ≠ 2 by decide)
    simpa using h
  set a : ℝ := dist B C with ha
  set b : ℝ := dist C A with hb
  set c : ℝ := dist A B with hc
  set s : ℝ := a + b + c with hs
  have ha_pos : 0 < a := by rw [ha]; exact dist_pos.mpr hBC
  have hb_pos : 0 < b := by rw [hb]; exact dist_pos.mpr hAC.symm
  have hc_pos : 0 < c := by rw [hc]; exact dist_pos.mpr hAB
  have hs_pos : 0 < s := by rw [hs]; linarith
  have hbc_pos : 0 < b + c := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hbc_ne : b + c ≠ 0 := ne_of_gt hbc_pos
  -- `Q` lies on `line A I`, so `Q - A` is a multiple of `I - A`.
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, Q -ᵥ A = lam • (I -ᵥ A) := by
    have h := hQAI
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
    obtain ⟨r, hr⟩ := h
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply, vadd_vsub]⟩
  -- `Q` lies on `line B C`, so `Q - B` is a multiple of `C - B`.
  obtain ⟨mu, hmu⟩ : ∃ mu : ℝ, Q -ᵥ B = mu • (C -ᵥ B) := by
    have h := hQBC
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
    obtain ⟨r, hr⟩ := h
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply, vadd_vsub]⟩
  have hQA : Q -ᵥ A = (B -ᵥ A) + mu • (C -ᵥ B) := by
    rw [← vsub_add_vsub_cancel Q B A, hmu, add_comm]
  -- Comparing the two expressions for `Q - A` in the basis `(B - A, C - A)`.
  have h1 : (B -ᵥ A) + mu • (C -ᵥ B) =
      (lam * (b / s)) • (B -ᵥ A) + (lam * (c / s)) • (C -ᵥ A) := by
    rw [← hQA, hlam, hbary, smul_add, smul_smul, smul_smul]
  have hCB : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := by
    rw [vsub_sub_vsub_cancel_right C B A]
  rw [hCB] at h1
  have hkey : (lam * (b / s) - 1 + mu) • (B -ᵥ A) + (lam * (c / s) - mu) • (C -ᵥ A) = 0 := by
    have h2 : (lam * (b / s)) • (B -ᵥ A) + (lam * (c / s)) • (C -ᵥ A)
        - ((B -ᵥ A) + mu • ((C -ᵥ A) - (B -ᵥ A))) = 0 := by
      rw [h1, sub_self]
    rw [← h2]
    module
  -- Linear independence of `B - A` and `C - A` forces both coefficients to vanish.
  have hlin := linearIndependent_vsub_of_affineIndependent (A := A) (B := B) (C := C) hABC
  have hsum : ∑ i : Fin 2,
      ![lam * (b / s) - 1 + mu, lam * (c / s) - mu] i • ![B -ᵥ A, C -ᵥ A] i = 0 := by
    simpa [Fin.sum_univ_two] using hkey
  have hc0 : lam * (b / s) - 1 + mu = 0 := by
    have := (Fintype.linearIndependent_iff.mp hlin)
      ![lam * (b / s) - 1 + mu, lam * (c / s) - mu] hsum 0
    simpa using this
  have hc1 : lam * (c / s) - mu = 0 := by
    have := (Fintype.linearIndependent_iff.mp hlin)
      ![lam * (b / s) - 1 + mu, lam * (c / s) - mu] hsum 1
    simpa using this
  -- Solving for `lam` gives `lam = (a + b + c) / (b + c)`.
  have h2 : lam * ((b + c) / s) = 1 := by
    have h1' : lam * (b / s) + lam * (c / s) = 1 := by linarith
    rw [← h1']
    ring
  have h3 : lam * (b + c) = s := by
    field_simp at h2
    linarith
  have hlam_eq : lam = s / (b + c) := (eq_div_iff hbc_ne).mpr h3
  rw [hlam, hlam_eq]
