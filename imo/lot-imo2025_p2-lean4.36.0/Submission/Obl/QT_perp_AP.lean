import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.QT_perp_AP`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.QT_perp_AP`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/QT_perp_AP/`
belong to this obligation.
-/

open scoped InnerProductSpace

namespace Submission.Obl.QT_perp_AP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Chord lemma: if `e` and `a` are on the circle around `0` and `e - a` is parallel to `d`,
then `a + e` is orthogonal to `d`. -/
lemma chord_inner_eq_zero {a e d : V} {s : ℝ}
    (hse : e - a = s • d) (hs : s ≠ 0) (h : ‖e‖ = ‖a‖) :
    ⟪a + e, d⟫_ℝ = 0 := by
  have h0 : ⟪a + e, a - e⟫_ℝ = 0 := (real_inner_add_sub_eq_zero_iff a e).mpr h.symm
  have hae : a - e = -(s • d) := by rw [← hse]; abel
  rw [hae, inner_neg_right, real_inner_smul_right, neg_eq_zero, mul_eq_zero] at h0
  exact h0.resolve_left hs

/-- Perpendicular-bisector lemma: if `q` is equidistant from `e` and `f`, and `e - f` is a
nonzero multiple of `d`, then `2 q - e - f` is orthogonal to `d`. -/
lemma perp_bisector_inner_eq_zero {q e f d : V} {t : ℝ}
    (hef : e - f = t • d) (ht : t ≠ 0) (h : ‖q - e‖ = ‖q - f‖) :
    ⟪(2 : ℝ) • q - e - f, d⟫_ℝ = 0 := by
  have h0 : ⟪(q - e) + (q - f), (q - e) - (q - f)⟫_ℝ = 0 :=
    (real_inner_add_sub_eq_zero_iff (q - e) (q - f)).mpr h
  have hplus : (q - e) + (q - f) = (2 : ℝ) • q - e - f := by
    rw [two_smul ℝ]; abel
  have hminus : (q - e) - (q - f) = (-t) • d := by
    rw [show (q - e) - (q - f) = -(e - f) by abel, hef, neg_smul]
  rw [hplus, hminus, real_inner_smul_right] at h0
  have ht' : (-t : ℝ) ≠ 0 := neg_ne_zero.mpr ht
  exact (mul_eq_zero.mp h0).resolve_left ht'

/-- The main algebraic combination: `E` and `A` on the circle around `0`, `F` and `A` on the
circle around `n`, and `Q` equidistant from `E` and `F`, with `A, E, F` on a line in direction
`d`; then the point reflection `n - a` of `a` in the midpoint of `0` and `n` satisfies
`⟪(n - a) - q, d⟫ = 0`. -/
lemma key {a n d e f q : V} {s u : ℝ}
    (hse : e - a = s • d) (hsf : f - a = u • d)
    (hs : s ≠ 0) (hu : u ≠ 0) (hsu : s ≠ u)
    (hA : ‖e‖ = ‖a‖) (hF : ‖f - n‖ = ‖a - n‖) (hQ : ‖q - e‖ = ‖q - f‖) :
    ⟪(n - a) - q, d⟫_ℝ = 0 := by
  have h1 : ⟪a + e, d⟫_ℝ = 0 := chord_inner_eq_zero hse hs hA
  have h2 : ⟪(a - n) + (f - n), d⟫_ℝ = 0 := by
    refine chord_inner_eq_zero (a := a - n) (e := f - n) (s := u) ?_ hu hF
    rw [← hsf]; abel
  have h3 : ⟪(2 : ℝ) • q - e - f, d⟫_ℝ = 0 := by
    refine perp_bisector_inner_eq_zero (t := s - u) ?_ (sub_ne_zero.mpr hsu) hQ
    calc e - f = (e - a) - (f - a) := by abel
      _ = s • d - u • d := by rw [hse, hsf]
      _ = (s - u) • d := (sub_smul s u d).symm
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h1 h2 h3 ⊢
  linarith

end Submission.Obl.QT_perp_AP

theorem Submission.QT_perp_AP : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)], ∀ {M N A B C D P E F H : Pt} {Ω Γ : EuclideanGeometry.Sphere Pt}, Ω.center = M → Γ.center = N → Ω.radius < Γ.radius → A ∈ (Ω ∩ Γ : Set Pt) → B ∈ (Ω ∩ Γ : Set Pt) → A ≠ B → M ≠ N → C ∈ (line[ℝ, M, N] ∩ Ω : Set Pt) → D ∈ (line[ℝ, M, N] ∩ Γ : Set Pt) → List.Sbtw ℝ [C, M, N, D] → (hACD : AffineIndependent ℝ ![A, C, D]) → P = Affine.Simplex.circumcenter (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt) → E ∈ (line[ℝ, A, P] ∩ Ω : Set Pt) → E ≠ A → F ∈ (line[ℝ, A, P] ∩ Γ : Set Pt) → F ≠ A → (hPMN : AffineIndependent ℝ ![P, M, N]) → H = Affine.Triangle.orthocenter (⟨![P, M, N], hPMN⟩ : Affine.Triangle ℝ Pt) → (hBEF : AffineIndependent ℝ ![B, E, F]) → inner ℝ (((N -ᵥ A) +ᵥ M) -ᵥ Affine.Simplex.circumcenter (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt)) (P -ᵥ A) = 0 := by
  intro V Pt _ _ _ _ _ M N A B C D P E F H Ω Γ
    hΩc hΓc hRlt hA hB hAB hMN hC hD hSbtw hACD hP hE hEA hF hFA hPMN hH hBEF
  let Q : Pt := Affine.Simplex.circumcenter (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt)
  have hAΩ : dist A M = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hA.1
    rwa [hΩc] at h
  have hAΓ : dist A N = Γ.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hA.2
    rwa [hΓc] at h
  have hEΩ : dist E M = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hE.2
    rwa [hΩc] at h
  have hFΓ : dist F N = Γ.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hF.2
    rwa [hΓc] at h
  -- `E` and `F` lie on the line `AP`, so their differences with `A` are multiples of `P - A`
  have hEline : E ∈ line[ℝ, A, P] := hE.1
  have hFline : F ∈ line[ℝ, A, P] := hF.1
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hEline hFline
  obtain ⟨s, hs⟩ := hEline
  obtain ⟨u, hu⟩ := hFline
  have hse : E -ᵥ A = s • (P -ᵥ A) := by
    rw [← hs, AffineMap.lineMap_apply]; simp
  have hsf : F -ᵥ A = u • (P -ᵥ A) := by
    rw [← hu, AffineMap.lineMap_apply]; simp
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hse
    exact hEA (vsub_eq_zero_iff_eq.mp hse)
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hsf
    exact hFA (vsub_eq_zero_iff_eq.mp hsf)
  have hEF : E ≠ F := by
    intro hEq
    have h12 : (1 : Fin 3) = 2 := hBEF.injective (by simp [hEq])
    exact absurd h12 (by decide)
  have hsu : s ≠ u := by
    intro h0
    apply hEF
    have h1 : E -ᵥ F = 0 := by
      rw [← vsub_sub_vsub_cancel_right E F A, hse, hsf, h0, sub_self]
    exact vsub_eq_zero_iff_eq.mp h1
  -- `Q` is equidistant from `E` and `F`
  have hcirc := fun i : Fin 3 =>
    Affine.Simplex.dist_circumcenter_eq_circumradius
      (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt) i
  have hQE : dist E Q = (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt).circumradius := by
    have h := hcirc 1
    simpa using h
  have hQF : dist F Q = (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt).circumradius := by
    have h := hcirc 2
    simpa using h
  have hQEF : dist Q E = dist Q F := by
    rw [dist_comm Q E, dist_comm Q F, hQE, hQF]
  -- convert everything to the vector form required by `key`
  have hse' : (E -ᵥ M) - (A -ᵥ M) = s • (P -ᵥ A) := by
    rw [vsub_sub_vsub_cancel_right]; exact hse
  have hsf' : (F -ᵥ M) - (A -ᵥ M) = u • (P -ᵥ A) := by
    rw [vsub_sub_vsub_cancel_right]; exact hsf
  have hA' : ‖E -ᵥ M‖ = ‖A -ᵥ M‖ := by
    simpa [dist_eq_norm_vsub V] using hEΩ.trans hAΩ.symm
  have hF' : ‖(F -ᵥ M) - (N -ᵥ M)‖ = ‖(A -ᵥ M) - (N -ᵥ M)‖ := by
    rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right]
    simpa [dist_eq_norm_vsub V] using hFΓ.trans hAΓ.symm
  have hQ' : ‖(Q -ᵥ M) - (E -ᵥ M)‖ = ‖(Q -ᵥ M) - (F -ᵥ M)‖ := by
    rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right]
    rw [dist_eq_norm_vsub V] at hQEF
    rw [dist_eq_norm_vsub V] at hQEF
    exact hQEF
  have hkey := Submission.Obl.QT_perp_AP.key hse' hsf' hs0 hu0 hsu hA' hF' hQ'
  have hconv : ((N -ᵥ A) +ᵥ M) -ᵥ Q = ((N -ᵥ M) - (A -ᵥ M)) - (Q -ᵥ M) := by
    rw [vadd_vsub_assoc, vsub_sub_vsub_cancel_right, sub_eq_add_neg, neg_vsub_eq_vsub_rev]
  rw [hconv]
  exact hkey
