import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.tangent_at_antipode`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.tangent_at_antipode`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/tangent_at_antipode/`
belong to this obligation.
-/

open scoped RealInnerProductSpace Affine
open AffineSubspace

namespace Submission.Obl.tangent_at_antipode

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)]

omit [Fact (Module.finrank ℝ V = 2)] in
/-- The affine span of the face of `⟨![A, B, C], hABC⟩` opposite the vertex `B` is the line `AC`. -/
lemma affineSpan_faceOpposite_one (A B C : Pt) (hABC : AffineIndependent ℝ ![A, B, C]) :
    affineSpan ℝ (Set.range ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).faceOpposite 1).points)
      = line[ℝ, A, C] := by
  have hrange : Set.range ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).faceOpposite 1).points
      = ({A, C} : Set Pt) := by
    rw [Affine.Simplex.range_faceOpposite_points]
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  rw [hrange]

omit [Fact (Module.finrank ℝ V = 2)] in
/-- The affine span of the face of `⟨![A, B, C], hABC⟩` opposite the vertex `C` is the line `AB`. -/
lemma affineSpan_faceOpposite_two (A B C : Pt) (hABC : AffineIndependent ℝ ![A, B, C]) :
    affineSpan ℝ (Set.range ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).faceOpposite 2).points)
      = line[ℝ, A, B] := by
  have hrange : Set.range ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).faceOpposite 2).points
      = ({A, B} : Set Pt) := by
    rw [Affine.Simplex.range_faceOpposite_points]
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  rw [hrange]

/-- If `X` lies on `line BC`, `X ≠ C`, and the line through `X` parallel to `AC` is tangent to
the incircle `ω` of the triangle `ABC`, then that line is the tangent to `ω` at the point
reflection in `I` of the touchpoint of the incircle with `AC`. -/
theorem tangent_at_antipode_aux
    (A B C I X : Pt) (ω : EuclideanGeometry.Sphere Pt) (T : Affine.Triangle ℝ Pt)
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hT : T = (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt))
    (hI : T.incenter = I) (hω : T.insphere = ω)
    (hface : affineSpan ℝ (Set.range (T.faceOpposite 1).points) = line[ℝ, A, C])
    (hXmem : X ∈ line[ℝ, B, C]) (hXneC : X ≠ C)
    (hXtan : ω.IsTangent (AffineSubspace.mk' X (line[ℝ, A, C]).direction)) :
    AffineSubspace.mk' X (line[ℝ, A, C]).direction
      = ω.orthRadius (Equiv.pointReflection I (T.touchpoint ∅ 1)) := by
  subst hT
  have hAneC : A ≠ C := by
    intro h
    have hinj := hABC.injective
    have h' : (0 : Fin 3) = 2 := hinj (by simpa using h)
    exact absurd h' (by decide)
  have htanE : ω.IsTangentAt ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).touchpoint ∅ 1)
      (line[ℝ, A, C]) := by
    have h := (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).isTangentAt_insphere_touchpoint 1
    rw [hω, hface] at h
    exact h
  have hEω : ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).touchpoint ∅ 1) ∈ ω := by
    rw [← hω]
    exact (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).touchpoint_mem_insphere 1
  have hrad : ω.radius ≠ 0 := by
    rw [← hω]
    exact ne_of_gt (by simpa using (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).inradius_pos)
  have hfr : Module.finrank ℝ (line[ℝ, A, C]).direction + 1 = Module.finrank ℝ V := by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.2 hAneC.symm)]
    have := Fact.out (p := (Module.finrank ℝ V = 2))
    omega
  have hEeq : ω.orthRadius ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).touchpoint ∅ 1)
      = line[ℝ, A, C] :=
    (htanE.eq_orthRadius_of_finrank_add_one_eq hrad hfr).symm
  have hpar : AffineSubspace.mk' X (line[ℝ, A, C]).direction
      ∥ ω.orthRadius ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).touchpoint ∅ 1) := by
    rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
    refine ⟨?_, ?_⟩
    · rw [hEeq, AffineSubspace.direction_mk']
    · have h1 : AffineSubspace.mk' X (line[ℝ, A, C]).direction ≠ ⊥ :=
        (AffineSubspace.nonempty_iff_ne_bot _).1 ⟨X, AffineSubspace.self_mem_mk' _ _⟩
      have h2 : ω.orthRadius ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).touchpoint ∅ 1)
          ≠ ⊥ :=
        (AffineSubspace.nonempty_iff_ne_bot _).1
          ⟨_, EuclideanGeometry.Sphere.self_mem_orthRadius _ _⟩
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have hcenter : ω.center = I := by
    rw [← hω]
    simpa using hI
  have hcases := hXtan.eq_orthRadius_or_eq_orthRadius_pointReflection_of_parallel_orthRadius
    hpar hEω
  rcases hcases with h | h
  · exfalso
    have hXorth : X ∈ ω.orthRadius ((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).touchpoint ∅ 1) := by
      rw [← h]
      exact AffineSubspace.self_mem_mk' X _
    have hXlineAC : X ∈ line[ℝ, A, C] := hEeq ▸ hXorth
    have hline1 : line[ℝ, C, X] = line[ℝ, A, C] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne
        (right_mem_affineSpan_pair _ _ _) hXlineAC hXneC.symm
    have hline2 : line[ℝ, C, X] = line[ℝ, B, C] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne
        (right_mem_affineSpan_pair _ _ _) hXmem hXneC.symm
    have hline : line[ℝ, A, C] = line[ℝ, B, C] := hline1.symm.trans hline2
    have hAin : A ∈ line[ℝ, B, C] := by
      rw [← hline]
      exact left_mem_affineSpan_pair _ _ _
    have hAnotin : A ∉ line[ℝ, B, C] := by
      have h := (hABC.mem_affineSpan_iff (0 : Fin 3) ({1, 2} : Set (Fin 3))).mp
      simpa using h
    exact hAnotin hAin
  · rw [h, hcenter]

end Submission.Obl.tangent_at_antipode

theorem Submission.tangent_at_antipode : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (A B C I X Y : Pt) (ω : EuclideanGeometry.Sphere Pt) (T : Affine.Triangle ℝ Pt) (hABC : AffineIndependent ℝ ![A, B, C]), T = (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) → T.incenter = I → T.insphere = ω → X ∈ line[ℝ, B, C] → X ≠ C → ω.IsTangent (AffineSubspace.mk' X (line[ℝ, A, C]).direction) → Y ∈ line[ℝ, B, C] → Y ≠ B → ω.IsTangent (AffineSubspace.mk' Y (line[ℝ, A, B]).direction) → AffineSubspace.mk' X (line[ℝ, A, C]).direction = ω.orthRadius (Equiv.pointReflection I (T.touchpoint ∅ 1)) ∧ AffineSubspace.mk' Y (line[ℝ, A, B]).direction = ω.orthRadius (Equiv.pointReflection I (T.touchpoint ∅ 2)) := by
  intro V Pt hV hV' hPt hTors hfr A B C I X Y ω T hABC hT hI hω hXmem hXneC hXtan hYmem hYneB hYtan
  constructor
  · refine Submission.Obl.tangent_at_antipode.tangent_at_antipode_aux A B C I X ω T hABC hT hI hω
      ?_ hXmem hXneC hXtan
    rw [hT]
    exact Submission.Obl.tangent_at_antipode.affineSpan_faceOpposite_one A B C hABC
  · -- swap the second and third vertices to apply the same lemma to `Y`
    set e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2 with he
    have he0 : e 0 = 0 := by decide
    have he1 : e 1 = 2 := by decide
    have he2 : e 2 = 1 := by decide
    have hes0 : e.symm 0 = 0 := by decide
    have hes1 : e.symm 1 = 2 := by decide
    have hes2 : e.symm 2 = 1 := by decide
    have hACB : ![A, C, B] = ![A, B, C] ∘ e := by
      funext i
      fin_cases i <;> simp [he0, he1, he2]
    have hABC' : AffineIndependent ℝ ![A, C, B] := by
      rw [hACB]
      exact (affineIndependent_equiv e (p := ![A, B, C])).2 hABC
    have hT' : T.reindex e = (⟨![A, C, B], hABC'⟩ : Affine.Triangle ℝ Pt) := by
      ext i
      fin_cases i <;> simp [hT, hes0, hes1, hes2]
    have hI' : (T.reindex e).incenter = I := by
      rw [Affine.Simplex.incenter_reindex]
      exact hI
    have hω' : (T.reindex e).insphere = ω := by
      rw [Affine.Simplex.insphere_reindex]
      exact hω
    have htouch : (T.reindex e).touchpoint ∅ 1 = T.touchpoint ∅ 2 := by
      have h := T.touchpoint_reindex e ∅ 1
      simpa [hes1] using h
    have hface' : affineSpan ℝ (Set.range ((T.reindex e).faceOpposite 1).points) = line[ℝ, A, B] := by
      rw [Affine.Simplex.range_faceOpposite_reindex, hes1, hT]
      exact Submission.Obl.tangent_at_antipode.affineSpan_faceOpposite_two A B C hABC
    have hYmem' : Y ∈ line[ℝ, C, B] := by
      rw [affineSpan_pair_comm]
      exact hYmem
    have hres := Submission.Obl.tangent_at_antipode.tangent_at_antipode_aux A C B I Y ω
      (T.reindex e) hABC' hT' hI' hω' hface' hYmem' hYneB hYtan
    simpa [htouch] using hres
