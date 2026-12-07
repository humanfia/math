import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.iso_mirror_angles`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iso_mirror_angles`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iso_mirror_angles/`
belong to this obligation.
-/


open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.iso_mirror_angles

lemma linearIndependent_vsub_of_not_collinear {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    LinearIndependent ℝ ![A - C, B - C] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    have h1 : s • (A - C) = 0 := by simpa using hst
    rcases smul_eq_zero.mp h1 with hs | hAC
    · exact ⟨hs, rfl⟩
    · exact absurd (sub_eq_zero.mp hAC) (ne₁₃_of_not_collinear h)
  · exfalso
    have hst' : t • (B - C) + s • (A - C) = 0 := by rw [add_comm]; exact hst
    have h1 : t • (B - C) = -(s • (A - C)) := eq_neg_of_add_eq_zero_left hst'
    have hb : B - C = (-(t⁻¹ * s)) • (A - C) := by
      calc B - C = t⁻¹ • (t • (B - C)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = t⁻¹ • (-(s • (A - C))) := by rw [h1]
        _ = -(t⁻¹ • (s • (A - C))) := by rw [smul_neg]
        _ = (-(t⁻¹ * s)) • (A - C) := by rw [smul_smul, neg_smul]
    apply h
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨C, A - C, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-(t⁻¹ * s), by rw [← hb]; simp⟩
    · exact ⟨0, by simp⟩

/-- If in a two-dimensional real inner product space two vectors `x` and `y` are both expressed
as `r • e + s • b` with positive coefficient of `b` and `{e, b}` linearly independent, and the
unoriented angles from `e` to `x` and from `e` to `y` agree, then `x` and `y` are on the same
ray. -/
lemma sameRay_of_angle_eq_of_smul_add {e b x y : Plane} {r₁ r₂ s₁ s₂ : ℝ}
    (hli : LinearIndependent ℝ ![e, b])
    (hx : x = r₁ • e + r₂ • b) (hy : y = s₁ • e + s₂ • b)
    (hr₂ : 0 < r₂) (hs₂ : 0 < s₂)
    (hangle : InnerProductGeometry.angle e x = InnerProductGeometry.angle e y) :
    SameRay ℝ x y := by
  haveI : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩
  let o : Orientation ℝ Plane (Fin 2) :=
    (Module.finBasisOfFinrankEq ℝ Plane (Fact.out : Module.finrank ℝ Plane = 2)).orientation
  have he : e ≠ 0 := by
    intro h0
    have := (LinearIndependent.pair_iff.mp hli) 1 0 (by rw [h0]; simp)
    exact one_ne_zero this.1
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 : r₁ • e + r₂ • b = 0 := by rw [← hx, h0]
    have := (LinearIndependent.pair_iff.mp hli) r₁ r₂ h1
    linarith [this.2]
  have hy0 : y ≠ 0 := by
    intro h0
    have h1 : s₁ • e + s₂ • b = 0 := by rw [← hy, h0]
    have := (LinearIndependent.pair_iff.mp hli) s₁ s₂ h1
    linarith [this.2]
  have hsign : (o.oangle e x).sign = (o.oangle e y).sign := by
    rw [hx, hy, o.oangle_sign_smul_add_smul_right, o.oangle_sign_smul_add_smul_right,
      sign_pos hr₂, sign_pos hs₂]
  have hoo : o.oangle e x = o.oangle e y := o.oangle_eq_of_angle_eq_of_sign_eq hangle hsign
  have hz : o.oangle x y = 0 := by
    have h := o.oangle_sub_left he hx0 hy0
    rw [hoo] at h
    simpa using h.symm
  exact o.oangle_eq_zero_iff_sameRay.mp hz

end Submission.Obl.iso_mirror_angles

theorem Submission.iso_mirror_angles : ∀ (A B C K L M N K' L' : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → dist A B = dist A C → EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C → EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K → L' = C + (dist B K / dist C L) • (L - C) → K' = B + (dist C L / dist B K) • (K - B) → (EuclideanGeometry.angle K B L' = EuclideanGeometry.angle L' N C ∧ EuclideanGeometry.angle L C K' = EuclideanGeometry.angle K' M B) := by
  intro A B C K L M N K' L' hABC hM hN hK hL hKa hLa h1 hAB h2 h3 hL' hK'
  -- Nondegeneracy
  have hABne : A ≠ B := ne₁₂_of_not_collinear hABC
  have hACne : A ≠ C := ne₁₃_of_not_collinear hABC
  have hBCne : B ≠ C := ne₂₃_of_not_collinear hABC
  have hliC : LinearIndependent ℝ ![A - C, B - C] :=
    Submission.Obl.iso_mirror_angles.linearIndependent_vsub_of_not_collinear hABC
  have hliB : LinearIndependent ℝ ![A - B, C - B] := by
    apply Submission.Obl.iso_mirror_angles.linearIndependent_vsub_of_not_collinear (A := A) (B := C) (C := B)
    simpa [Set.insert_comm, Set.pair_comm] using hABC
  -- Unpack the inside-triangle hypotheses
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hKcomb⟩ := hK
  obtain ⟨α', β', γ', hα', hβ', hγ', hsum', hLcomb⟩ := hL
  -- midpoint expressions
  have hMAB : M = (1/2 : ℝ) • A + (1/2 : ℝ) • B := by
    rw [hM, midpoint_eq_smul_add, invOf_eq_inv, smul_add]
    norm_num
  have hNAC : N = (1/2 : ℝ) • A + (1/2 : ℝ) • C := by
    rw [hN, midpoint_eq_smul_add, invOf_eq_inv, smul_add]
    norm_num
  -- Expressions of K - B and L - C in the bases
  have hKB : K - B = (β/2) • (A - B) + γ • (C - B) := by
    rw [hKcomb, hMAB]
    have hα' : α = 1 - β - γ := by linarith
    rw [hα']
    module
  have hLC : L - C = (β'/2) • (A - C) + α' • (B - C) := by
    rw [hLcomb, hNAC]
    have hγ' : γ' = 1 - α' - β' := by linarith
    rw [hγ']
    module
  -- positivity of the two distances
  have hp : 0 < dist B K := by
    rw [dist_pos]
    intro hKB_eq
    have h0 : K - B = 0 := by rw [hKB_eq]; simp
    rw [hKB] at h0
    have := (LinearIndependent.pair_iff.mp hliB) (β/2) γ h0
    linarith [this.2, hγ]
  have hq : 0 < dist C L := by
    rw [dist_pos]
    intro hLC_eq
    have h0 : L - C = 0 := by rw [hLC_eq]; simp
    rw [hLC] at h0
    have := (LinearIndependent.pair_iff.mp hliC) (β'/2) α' h0
    linarith [this.2, hα']
  -- The reflection in the perpendicular bisector of `BC`
  let ρ : Plane ≃ᵃⁱ[ℝ] Plane := EuclideanGeometry.reflection (AffineSubspace.perpBisector B C)
  have hρA : ρ A = A := by
    rw [EuclideanGeometry.reflection_eq_self_iff, AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact hAB
  have hρB : ρ B = C := by simp [ρ]
  have hρC : ρ C = B := by simp [ρ]
  have hρM : ρ M = N := by
    have h : ρ (midpoint ℝ A B) = midpoint ℝ (ρ A) (ρ B) :=
      AffineMap.map_midpoint ρ.toAffineMap A B
    rw [← hM, hρA, hρB] at h
    rw [h, ← hN]
  have hρN : ρ N = M := by
    have h : ρ (midpoint ℝ A C) = midpoint ℝ (ρ A) (ρ C) :=
      AffineMap.map_midpoint ρ.toAffineMap A C
    rw [← hN, hρA, hρC] at h
    rw [h, ← hM]
  -- `ρ K` lies on the ray `C L` at distance `BK` from `C`
  have hρK_C : ρ K - C = (β/2) • (A - C) + γ • (B - C) := by
    have hmv : ρ.linearIsometryEquiv (K - B) = ρ K - C := by
      have h := ρ.map_vsub K B
      rw [hρB] at h
      exact h
    rw [← hmv, hKB, map_add, map_smul, map_smul]
    have h1 : ρ.linearIsometryEquiv (A - B) = A - C := by
      have h := ρ.map_vsub A B
      rw [hρA, hρB] at h
      exact h
    have h2 : ρ.linearIsometryEquiv (C - B) = B - C := by
      have h := ρ.map_vsub C B
      rw [hρC, hρB] at h
      exact h
    rw [h1, h2]
  have hangle1 : InnerProductGeometry.angle (A - C) (L - C) =
      InnerProductGeometry.angle (A - C) (ρ K - C) := by
    have hmap : EuclideanGeometry.angle (ρ A) (ρ B) (ρ K) = EuclideanGeometry.angle A B K := by
      simpa only [AffineIsometryEquiv.coe_toAffineIsometry] using
        AffineIsometry.angle_map ρ.toAffineIsometry A B K
    rw [hρA, hρB] at hmap
    have hpt : EuclideanGeometry.angle A C (ρ K) = EuclideanGeometry.angle A C L :=
      hmap.trans ((EuclideanGeometry.angle_comm A B K).trans h1)
    simpa [EuclideanGeometry.angle, vsub_eq_sub] using hpt.symm
  have hLC0 : L - C ≠ 0 := by
    intro h0
    have h1 : (β'/2) • (A - C) + α' • (B - C) = 0 := by rw [← hLC, h0]
    have := (LinearIndependent.pair_iff.mp hliC) (β'/2) α' h1
    linarith [this.2, hα']
  have hρK0 : ρ K - C ≠ 0 := by
    intro h0
    have h1 : (β/2) • (A - C) + γ • (B - C) = 0 := by rw [← hρK_C, h0]
    have := (LinearIndependent.pair_iff.mp hliC) (β/2) γ h1
    linarith [this.2, hγ]
  have hSR : SameRay ℝ (L - C) (ρ K - C) :=
    Submission.Obl.iso_mirror_angles.sameRay_of_angle_eq_of_smul_add hliC hLC hρK_C hα' hγ hangle1
  obtain ⟨r, hr, hrL⟩ := hSR.exists_pos_left hLC0 hρK0
  have hρKdist : dist (ρ K) C = dist B K := by
    have h := ρ.dist_map K B
    rw [hρB] at h
    exact h.trans (dist_comm K B)
  have hρKn : ‖ρ K - C‖ = dist B K := by
    rw [← dist_eq_norm, hρKdist]
  have hLCn : ‖L - C‖ = dist C L := by
    rw [← dist_eq_norm, dist_comm]
  have hrq : r * dist C L = dist B K := by
    calc r * dist C L = r * ‖L - C‖ := by rw [hLCn]
      _ = ‖r • (L - C)‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ = ‖ρ K - C‖ := by rw [hrL]
      _ = dist B K := hρKn
  have hrval : r = dist B K / dist C L := (eq_div_iff hq.ne').mpr hrq
  have hρK : ρ K = L' := by
    have h1 : ρ K - C = (dist B K / dist C L) • (L - C) := by rw [← hrval, hrL]
    have h2 : L' - C = (dist B K / dist C L) • (L - C) := by
      rw [hL']; simp
    have hsub : ρ K - C = L' - C := by rw [h1, h2]
    calc ρ K = (ρ K - C) + C := by abel
      _ = (L' - C) + C := by rw [hsub]
      _ = L' := by abel
  -- `ρ L` lies on the ray `B K` at distance `CL` from `B`
  have hρL_B : ρ L - B = (β'/2) • (A - B) + α' • (C - B) := by
    have hmv : ρ.linearIsometryEquiv (L - C) = ρ L - B := by
      have h := ρ.map_vsub L C
      rw [hρC] at h
      exact h
    rw [← hmv, hLC, map_add, map_smul, map_smul]
    have h1 : ρ.linearIsometryEquiv (A - C) = A - B := by
      have h := ρ.map_vsub A C
      rw [hρA, hρC] at h
      exact h
    have h2 : ρ.linearIsometryEquiv (B - C) = C - B := by
      have h := ρ.map_vsub B C
      rw [hρB, hρC] at h
      exact h
    rw [h1, h2]
  have hangle2 : InnerProductGeometry.angle (A - B) (K - B) =
      InnerProductGeometry.angle (A - B) (ρ L - B) := by
    have hmap : EuclideanGeometry.angle (ρ A) (ρ C) (ρ L) = EuclideanGeometry.angle A C L := by
      simpa only [AffineIsometryEquiv.coe_toAffineIsometry] using
        AffineIsometry.angle_map ρ.toAffineIsometry A C L
    rw [hρA, hρC] at hmap
    have hpt : EuclideanGeometry.angle A B K = EuclideanGeometry.angle A B (ρ L) :=
      ((EuclideanGeometry.angle_comm A B K).trans h1).trans hmap.symm
    simpa [EuclideanGeometry.angle, vsub_eq_sub] using hpt
  have hKB0 : K - B ≠ 0 := by
    intro h0
    have h1 : (β/2) • (A - B) + γ • (C - B) = 0 := by rw [← hKB, h0]
    have := (LinearIndependent.pair_iff.mp hliB) (β/2) γ h1
    linarith [this.2, hγ]
  have hρL0 : ρ L - B ≠ 0 := by
    intro h0
    have h1 : (β'/2) • (A - B) + α' • (C - B) = 0 := by rw [← hρL_B, h0]
    have := (LinearIndependent.pair_iff.mp hliB) (β'/2) α' h1
    linarith [this.2, hα']
  have hSR2 : SameRay ℝ (K - B) (ρ L - B) :=
    Submission.Obl.iso_mirror_angles.sameRay_of_angle_eq_of_smul_add hliB hKB hρL_B hγ hα' hangle2
  obtain ⟨r2, hr2, hr2K⟩ := hSR2.exists_pos_left hKB0 hρL0
  have hρLdist : dist (ρ L) B = dist C L := by
    have h := ρ.dist_map L C
    rw [hρC] at h
    exact h.trans (dist_comm L C)
  have hρLn : ‖ρ L - B‖ = dist C L := by
    rw [← dist_eq_norm, hρLdist]
  have hKBn : ‖K - B‖ = dist B K := by
    rw [← dist_eq_norm, dist_comm]
  have hr2q : r2 * dist B K = dist C L := by
    calc r2 * dist B K = r2 * ‖K - B‖ := by rw [hKBn]
      _ = ‖r2 • (K - B)‖ := by rw [norm_smul, Real.norm_of_nonneg hr2.le]
      _ = ‖ρ L - B‖ := by rw [hr2K]
      _ = dist C L := hρLn
  have hr2val : r2 = dist C L / dist B K := (eq_div_iff hp.ne').mpr hr2q
  have hρL : ρ L = K' := by
    have h1 : ρ L - B = (dist C L / dist B K) • (K - B) := by rw [← hr2val, hr2K]
    have h2 : K' - B = (dist C L / dist B K) • (K - B) := by
      rw [hK']; simp
    have hsub : ρ L - B = K' - B := by rw [h1, h2]
    calc ρ L = (ρ L - B) + B := by abel
      _ = (K' - B) + B := by rw [hsub]
      _ = K' := by abel
  have hρL' : ρ L' = K := by
    rw [← hρK]
    exact EuclideanGeometry.reflection_reflection (AffineSubspace.perpBisector B C) K
  have hρK' : ρ K' = L := by
    rw [← hρL]
    exact EuclideanGeometry.reflection_reflection (AffineSubspace.perpBisector B C) L
  refine ⟨?_, ?_⟩
  · have hstep1 : EuclideanGeometry.angle K B L' = EuclideanGeometry.angle L' C K := by
      have h : EuclideanGeometry.angle (ρ K) (ρ B) (ρ L') = EuclideanGeometry.angle K B L' := by
        simpa only [AffineIsometryEquiv.coe_toAffineIsometry] using
          AffineIsometry.angle_map ρ.toAffineIsometry K B L'
      rw [hρK, hρB, hρL'] at h
      exact h.symm
    have hstep2 : EuclideanGeometry.angle L' C K = EuclideanGeometry.angle L C K := by
      have hr' : (0:ℝ) < dist B K / dist C L := div_pos hp hq
      have hrv : (dist B K / dist C L) • (L -ᵥ C) = L' -ᵥ C := by
        rw [hL']; simp
      exact EuclideanGeometry.angle_smul_left_of_pos K hr' hrv
    have hstep3 : EuclideanGeometry.angle L C K = EuclideanGeometry.angle K M B := by
      rw [h3, EuclideanGeometry.angle_comm B M K]
    have hstep4 : EuclideanGeometry.angle K M B = EuclideanGeometry.angle L' N C := by
      have h : EuclideanGeometry.angle (ρ L') (ρ N) (ρ C) = EuclideanGeometry.angle L' N C := by
        simpa only [AffineIsometryEquiv.coe_toAffineIsometry] using
          AffineIsometry.angle_map ρ.toAffineIsometry L' N C
      rw [hρL', hρN, hρC] at h
      exact h
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  · have hstep1 : EuclideanGeometry.angle L C K' = EuclideanGeometry.angle K' B L := by
      have h : EuclideanGeometry.angle (ρ L) (ρ C) (ρ K') = EuclideanGeometry.angle L C K' := by
        simpa only [AffineIsometryEquiv.coe_toAffineIsometry] using
          AffineIsometry.angle_map ρ.toAffineIsometry L C K'
      rw [hρL, hρC, hρK'] at h
      exact h.symm
    have hstep2 : EuclideanGeometry.angle K' B L = EuclideanGeometry.angle K B L := by
      have hr' : (0:ℝ) < dist C L / dist B K := div_pos hq hp
      have hrv : (dist C L / dist B K) • (K -ᵥ B) = K' -ᵥ B := by
        rw [hK']; simp
      exact EuclideanGeometry.angle_smul_left_of_pos L hr' hrv
    have hstep3 : EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C := h2
    have hstep4 : EuclideanGeometry.angle L N C = EuclideanGeometry.angle K' M B := by
      have h : EuclideanGeometry.angle (ρ K') (ρ M) (ρ B) = EuclideanGeometry.angle K' M B := by
        simpa only [AffineIsometryEquiv.coe_toAffineIsometry] using
          AffineIsometry.angle_map ρ.toAffineIsometry K' M B
      rw [hρK', hρM, hρB] at h
      exact h
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

