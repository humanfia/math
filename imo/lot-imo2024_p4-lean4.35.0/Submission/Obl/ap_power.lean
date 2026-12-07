import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.ap_power`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.ap_power`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/ap_power/`
belong to this obligation.
-/

namespace Submission.Obl.ap_power

open EuclideanGeometry
open scoped RealInnerProductSpace

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- If `x ∈ s`, `y ∉ s` and `z ∈ s` lies on the line through `x` and `y`, then `z = x`. -/
lemma eq_of_mem_of_mem_line_of_left_mem_of_right_notMem
    {s : AffineSubspace ℝ Pt} {x y z : Pt} (hx : x ∈ s) (hy : y ∉ s) (hz : z ∈ s)
    (h : z ∈ line[ℝ, x, y]) : z = x := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  by_contra hne
  have hr : r ≠ 0 := by
    rintro rfl
    exact hne (AffineMap.lineMap_apply_zero x y)
  have hdir : r • (y -ᵥ x) ∈ s.direction := by
    have h1 := AffineSubspace.vsub_mem_direction hz hx
    rwa [AffineMap.lineMap_apply, vadd_vsub] at h1
  have hdir' : y -ᵥ x ∈ s.direction := by
    have h2 := s.direction.smul_mem r⁻¹ hdir
    rwa [inv_smul_smul₀ hr] at h2
  exact hy (by simpa using AffineSubspace.vadd_mem_of_mem_direction hdir' hx)

end Submission.Obl.ap_power

open EuclideanGeometry
open scoped RealInnerProductSpace

theorem Submission.ap_power : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (A B C I P : Pt) (ω : EuclideanGeometry.Sphere Pt) (hABC : AffineIndependent ℝ ![A, B, C]), (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).incenter = I → (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).insphere = ω → P ∈ (line[ℝ, A, I] ∩ (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).circumsphere : Set Pt) → P ≠ A → ∀ Q : Pt, Q ∈ line[ℝ, B, C] → Q ∈ line[ℝ, A, I] → ∃ c : ℝ, 0 < c ∧ (Equiv.pointReflection I A) -ᵥ Q = c • (P -ᵥ Q) ∧ dist Q (Equiv.pointReflection I A) * dist Q P = (dist Q I) ^ 2 ∧ (Equiv.pointReflection I A) ∉ line[ℝ, B, C] := by
  intro V Pt _ _ _ _ _ A B C I P ω hABC hI hω hP hPA Q hQBC hQAI
  let t : Affine.Triangle ℝ Pt := ⟨![A, B, C], hABC⟩
  have ht0 : t.points 0 = A := rfl
  have ht1 : t.points 1 = B := rfl
  have ht2 : t.points 2 = C := rfl
  -- Side lengths
  set α : ℝ := dist B C with hα
  set β : ℝ := dist C A with hβ
  set γ : ℝ := dist A B with hγ
  set S : ℝ := α + β + γ with hS
  have hAB : A ≠ B := by
    simpa using hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hAC : A ≠ C := by
    simpa using hABC.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hBC : B ≠ C := by
    simpa using hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hαpos : 0 < α := by rw [hα]; exact dist_pos.mpr hBC
  have hβpos : 0 < β := by rw [hβ]; exact dist_pos.mpr hAC.symm
  have hγpos : 0 < γ := by rw [hγ]; exact dist_pos.mpr hAB
  have hβγ : β + γ ≠ 0 := by positivity
  have hSpos : 0 < S := by rw [hS]; positivity
  have hSne : S ≠ 0 := hSpos.ne'
  -- strict triangle inequality α < β + γ
  have hαlt : α < β + γ := by
    have hle : α ≤ β + γ := by
      rw [hα, hβ, hγ]
      simpa only [dist_comm B C] using dist_triangle C A B
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have hAC' : dist A C = β := by rw [dist_comm, ← hβ]
      have hsum : dist B A + dist A C = dist B C := by
        rw [dist_comm B A, hAC', ← hγ, ← hα, h, hβ, hγ]
        ring
      have hw : Wbtw ℝ B A C := dist_add_dist_eq_iff.mp hsum
      have hcol : Collinear ℝ ({A, B, C} : Set Pt) := by
        have h' := hw.collinear
        have hset : ({B, A, C} : Set Pt) = {A, B, C} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rwa [hset] at h'
      have hnc : ¬ Collinear ℝ ({A, B, C} : Set Pt) :=
        affineIndependent_iff_not_collinear_set.mp hABC
      exact hnc hcol
  -- Circumsphere
  have hAc : A ∈ t.circumsphere := by rw [← ht0]; exact t.mem_circumsphere 0
  have hBc : B ∈ t.circumsphere := by rw [← ht1]; exact t.mem_circumsphere 1
  have hCc : C ∈ t.circumsphere := by rw [← ht2]; exact t.mem_circumsphere 2
  have hdistc : ∀ i : Fin 3, dist (t.points i) t.circumsphere.center = t.circumsphere.radius :=
    fun i => mem_sphere.1 (t.mem_circumsphere i)
  have hIint : I ∈ t.interior := by rw [← hI]; exact t.incenter_mem_interior
  have hIinside : dist I t.circumsphere.center < t.circumsphere.radius :=
    Affine.Simplex.dist_lt_of_mem_interior_of_strictConvexSpace t hIint (fun i => (hdistc i).le)
  -- P is the second intersection of line AI with the circumsphere
  have hPline : P ∈ line[ℝ, A, I] := hP.1
  have hPcirc : P ∈ t.circumsphere := hP.2
  have hPsec : P = t.circumsphere.secondInter A (I -ᵥ A) := by
    have h := (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hAc hPline).2 hPcirc
    rcases h with h | h
    · exact absurd h hPA
    · exact h
  have hSbtw_AI : Sbtw ℝ A I P := by
    rw [hPsec]
    exact Sphere.sbtw_secondInter hAc hIinside
  -- The face opposite 0 is the line BC
  have hcompl0 : ({0}ᶜ : Set (Fin 3)) = {1, 2} := by
    ext i; fin_cases i <;> simp
  have hrange0 : Set.range (t.faceOpposite 0).points = ({B, C} : Set Pt) := by
    rw [Affine.Simplex.range_faceOpposite_points, hcompl0]
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, (rfl | rfl), rfl⟩
      · exact Or.inl ht1
      · exact Or.inr ht2
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl rfl, ht1⟩
      · exact ⟨2, Or.inr rfl, ht2⟩
  have hA_not_BC : A ∉ line[ℝ, B, C] := by
    have h := t.points_notMem_affineSpan_faceOpposite 0
    rw [ht0, hrange0] at h
    exact h
  have hOpp : (line[ℝ, B, C]).SOppSide A P := by
    have h := Sphere.sOppSide_faceOpposite_secondInter_of_mem_interior
      (s := t.circumsphere) (sx := t) (i := 0) hAc (fun j => (hdistc j).le) hIint
    rw [hrange0, ht0, ← hPsec] at h
    exact h
  have hP_not_BC : P ∉ line[ℝ, B, C] := hOpp.right_notMem
  -- line AI = line AP
  have hlineAP : line[ℝ, A, P] = line[ℝ, A, I] := by
    apply le_antisymm
    · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _) hPline
    · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _)
        hSbtw_AI.wbtw.mem_affineSpan
  have hQAP : Q ∈ line[ℝ, A, P] := by rw [hlineAP]; exact hQAI
  -- power of Q with respect to the circumsphere
  have hpow : dist Q A * dist Q P = dist Q B * dist Q C := by
    have h1 := Sphere.mul_dist_eq_abs_power (s := t.circumsphere) (p := Q) (a := B) (b := C)
      hQBC hBc hCc
    have h2 := Sphere.mul_dist_eq_abs_power (s := t.circumsphere) (p := Q) (a := A) (b := P)
      hQAP hAc hPcirc
    rw [h2, h1]
  -- barycentric coordinates of I
  let side : Fin 3 → ℝ := ![α, β, γ]
  have hside0 : side 0 = α := by simp [side]
  have hside1 : side 1 = β := by simp [side]
  have hside2 : side 2 = γ := by simp [side]
  have hside_sum : ∑ i : Fin 3, side i = S := by
    rw [Fin.sum_univ_three, hside0, hside1, hside2, hS]
  have hface0 : (t.faceOpposite 0).volume = dist B C := by
    rw [Affine.Simplex.volume_eq_dist]
    have hf0 : (t.faceOpposite 0).points 0 = B := by
      rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
      simp [ht1]
    have hf1 : (t.faceOpposite 0).points 1 = C := by
      rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
      simp [ht2]
    rw [hf0, hf1]
  have hface1 : (t.faceOpposite 1).volume = dist C A := by
    rw [Affine.Simplex.volume_eq_dist]
    have hf0 : (t.faceOpposite 1).points 0 = A := by
      rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
      simp [ht0]
    have hf1 : (t.faceOpposite 1).points 1 = C := by
      rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
      simp [ht2]
    rw [hf0, hf1, dist_comm]
  have hface2 : (t.faceOpposite 2).volume = dist A B := by
    rw [Affine.Simplex.volume_eq_dist]
    have hf0 : (t.faceOpposite 2).points 0 = A := by
      rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
      simp [ht0]
    have hf1 : (t.faceOpposite 2).points 1 = B := by
      rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
      have hidx : Fin.succAbove (2 : Fin 3)
          (Fin.cast (Nat.sub_one_add_one (NeZero.ne 2)) (1 : Fin 2)) = 1 := by decide
      rw [hidx, ht1]
    rw [hf0, hf1]
  have hfacevol : ∀ i : Fin 3, (t.faceOpposite i).volume = side i := by
    intro i
    fin_cases i
    · show (t.faceOpposite 0).volume = side 0
      rw [hface0, hside0, hα]
    · show (t.faceOpposite 1).volume = side 1
      rw [hface1, hside1, hβ]
    · show (t.faceOpposite 2).volume = side 2
      rw [hface2, hside2, hγ]
  have hvol : ∀ i : Fin 3, t.volume = (2 : ℝ)⁻¹ * t.height i * side i := by
    intro i
    rw [Affine.Simplex.volume_eq t i, hfacevol i]
    norm_num
  have hheight : ∀ i : Fin 3, side i * t.height i = 2 * t.volume := by
    intro i
    have hv := hvol i
    have hs : side i ≠ 0 := by
      fin_cases i
      · show side 0 ≠ 0
        rw [hside0, hα]; exact hαpos.ne'
      · show side 1 ≠ 0
        rw [hside1, hβ]; exact hβpos.ne'
      · show side 2 ≠ 0
        rw [hside2, hγ]; exact hγpos.ne'
    field_simp at hv ⊢
    linarith [hv]
  have hbary : I = Finset.univ.affineCombination ℝ t.points (fun i => side i / S) := by
    symm
    have hwsum : ∑ i : Fin 3, side i / S = 1 := by
      rw [← Finset.sum_div, hside_sum, div_self hSne]
    have hmem : Finset.univ.affineCombination ℝ t.points (fun i => side i / S) ∈
        affineSpan ℝ (Set.range t.points) := by
      apply affineCombination_mem_affineSpan
      exact hwsum
    have hinner : Finset.univ.affineCombination ℝ t.points (fun i => side i / S) = t.incenter := by
      refine (t.exists_forall_signedInfDist_eq_iff_eq_incenter hmem).1 ⟨2 * t.volume / S, fun i => ?_⟩
      rw [Affine.Simplex.signedInfDist_affineCombination (s := t) (i := i) hwsum]
      have hproj : ‖t.points i -ᵥ (t.faceOpposite i).orthogonalProjectionSpan (t.points i)‖ =
          t.height i := by
        rw [Affine.Simplex.height, Affine.Simplex.altitudeFoot, dist_eq_norm_vsub]
      rw [hproj]
      have hh := hheight i
      field_simp [hSne]
      linarith [hh]
    rw [hinner, hI]
  -- I - A = (β/S)(B-A) + (γ/S)(C-A)
  have hIvec : I -ᵥ A = (β / S) • (B -ᵥ A) + (γ / S) • (C -ᵥ A) := by
    have hwsum : ∑ i : Fin 3, side i / S = 1 := by
      rw [← Finset.sum_div, hside_sum, div_self hSne]
    have h := Finset.sum_smul_vsub_const_eq_affineCombination_vsub (s := Finset.univ)
      (fun i => side i / S) t.points A hwsum
    rw [← hbary] at h
    rw [← h, Fin.sum_univ_three]
    simp [side, ht0, ht1, ht2]
  -- barycentric coordinates of Q through affine independence
  let wA : Fin 3 → ℝ := Pi.single (0 : Fin 3) (1 : ℝ)
  let wI : Fin 3 → ℝ := fun i => side i / S
  have hwA1 : ∑ i : Fin 3, wA i = 1 := by simp [wA]
  have hwI1 : ∑ i : Fin 3, wI i = 1 := by
    rw [show (∑ i : Fin 3, wI i) = ∑ i : Fin 3, side i / S from rfl, ← Finset.sum_div, hside_sum,
      div_self hSne]
  have hwA_pt : Finset.univ.affineCombination ℝ t.points wA = A := by
    have h := Finset.affineCombination_piSingle (s := Finset.univ) (k := ℝ) (p := t.points)
      (i := (0 : Fin 3)) (by simp)
    rw [show wA = Pi.single (0 : Fin 3) (1 : ℝ) from rfl, h, ht0]
  have hwI_pt : Finset.univ.affineCombination ℝ t.points wI = I := by
    rw [show wI = fun i => side i / S from rfl]
    exact hbary.symm
  have hQmem : Q ∈ affineSpan ℝ (Set.range t.points) := by
    have hle : line[ℝ, B, C] ≤ affineSpan ℝ (Set.range t.points) := by
      rw [← hrange0]
      exact t.affineSpan_faceOpposite_le 0
    exact hle hQBC
  obtain ⟨w, hw1, hQw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hQmem
  have hw0 : w 0 = 0 := by
    have h : Finset.univ.affineCombination ℝ t.points w ∈
        affineSpan ℝ (Set.range (t.faceOpposite 0).points) := by
      rw [← hQw, hrange0]
      exact hQBC
    exact (t.affineCombination_mem_affineSpan_faceOpposite_iff hw1).mp h
  have hpair : ∃ r : ℝ, ∀ i : Fin 3, w i = r * (wI i - wA i) + wA i := by
    have h : Finset.univ.affineCombination ℝ t.points w ∈
        line[ℝ, Finset.univ.affineCombination ℝ t.points wA,
          Finset.univ.affineCombination ℝ t.points wI] := by
      rw [hwA_pt, hwI_pt, ← hQw]
      exact hQAI
    simpa using (affineCombination_mem_affineSpan_pair t.independent hw1 hwA1 hwI1).mp h
  obtain ⟨r, hr⟩ := hpair
  have hwI0 : wI 0 = α / S := by simp [wI, hside0]
  have hwI1' : wI 1 = β / S := by simp [wI, hside1]
  have hwI2 : wI 2 = γ / S := by simp [wI, hside2]
  have hwA0 : wA 0 = 1 := by simp [wA]
  have hwA1' : wA 1 = 0 := by simp [wA]
  have hwA2 : wA 2 = 0 := by simp [wA]
  have hrval : r = S / (β + γ) := by
    have h0 := hr 0
    rw [hw0, hwI0, hwA0] at h0
    have h2 : (α : ℝ) / S - 1 = -(β + γ) / S := by
      field_simp [hSne]; rw [hS]; ring
    rw [h2] at h0
    field_simp [hSne, hβγ] at h0 ⊢
    linarith
  have hw_eq : w = fun i => ![0, β / (β + γ), γ / (β + γ)] i := by
    funext i
    fin_cases i
    · show w 0 = 0
      rw [hw0]
    · show w 1 = β / (β + γ)
      have h1 := hr 1
      rw [hwI1', hwA1'] at h1
      rw [hrval] at h1
      rw [h1]
      field_simp [hSne, hβγ]
      ring
    · show w 2 = γ / (β + γ)
      have h2 := hr 2
      rw [hwI2, hwA2] at h2
      rw [hrval] at h2
      rw [h2]
      field_simp [hSne, hβγ]
      ring
  have hQvec : Q -ᵥ A = (β / (β + γ)) • (B -ᵥ A) + (γ / (β + γ)) • (C -ᵥ A) := by
    have hQw' : Q = Finset.univ.affineCombination ℝ t.points
        (fun i => ![0, β / (β + γ), γ / (β + γ)] i) := by
      rw [hQw, hw_eq]
    have hsum1 : ∑ i : Fin 3, (![0, β / (β + γ), γ / (β + γ)] : Fin 3 → ℝ) i = 1 := by
      rw [Fin.sum_univ_three]
      simp
      field_simp [hβγ]
    have h := Finset.sum_smul_vsub_const_eq_affineCombination_vsub (s := Finset.univ)
      (fun i => (![0, β / (β + γ), γ / (β + γ)] : Fin 3 → ℝ) i) t.points A hsum1
    rw [← hQw'] at h
    rw [← h, Fin.sum_univ_three]
    simp [ht0, ht1, ht2]
  -- Q ≠ A and Q ≠ P
  have hQA_ne : Q ≠ A := by
    intro h; exact hA_not_BC (h ▸ hQBC)
  have hQP_ne : Q ≠ P := by
    intro h; exact hP_not_BC (h ▸ hQBC)
  -- Sbtw A Q P
  have hcol : Collinear ℝ ({Q, A, P} : Set Pt) := by
    have h := collinear_insert_of_mem_affineSpan_pair (k := ℝ) (p₁ := Q) (p₂ := A) (p₃ := P) hQAP
    simpa [Set.insert_comm] using h
  have hSbtw_AQP : Sbtw ℝ A Q P := by
    rcases hcol.wbtw_or_wbtw_or_wbtw with hw | hw | hw
    · -- Wbtw Q A P : A between Q and P
      exfalso
      obtain ⟨t, ht, htQ⟩ := hw
      by_cases ht0 : t = 0
      · rw [ht0, AffineMap.lineMap_apply_zero] at htQ
        exact hA_not_BC (htQ ▸ hQBC)
      · have htpos : (0 : ℝ) < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hss : (line[ℝ, B, C]).SSameSide P A := by
          rw [← htQ]
          exact AffineSubspace.sSameSide_lineMap_right hQBC hP_not_BC htpos
        exact hOpp.not_sSameSide hss.symm
    · -- Wbtw A P Q : P between A and Q
      exfalso
      obtain ⟨t, ht, htQ⟩ := hw
      by_cases ht1 : t = 1
      · rw [ht1, AffineMap.lineMap_apply_one] at htQ
        exact hP_not_BC (htQ ▸ hQBC)
      · have htlt : (0 : ℝ) < 1 - t := by
          have : t < 1 := lt_of_le_of_ne ht.2 ht1
          linarith
        have hss : (line[ℝ, B, C]).SSameSide A P := by
          have heq : AffineMap.lineMap Q A (1 - t) = P := by
            rw [AffineMap.lineMap_apply_one_sub]
            exact htQ
          rw [← heq]
          exact AffineSubspace.sSameSide_lineMap_right hQBC hA_not_BC htlt
        exact hOpp.not_sSameSide hss
    · -- Wbtw P Q A : Q between P and A
      exact ⟨wbtw_comm.mp hw, hQA_ne, hQP_ne⟩
  -- ===== Algebra =====
  set lam : ℝ := (β + γ) / S with hlam
  have hlamvec : I -ᵥ A = lam • (Q -ᵥ A) := by
    have hc1 : (β + γ) / S * (β / (β + γ)) = β / S := by
      field_simp [hSne, hβγ]
    have hc2 : (β + γ) / S * (γ / (β + γ)) = γ / S := by
      field_simp [hSne, hβγ]
    rw [hIvec, hQvec, hlam, smul_add, smul_smul, smul_smul, hc1, hc2]
  have hlam_pos : 0 < lam := by
    rw [hlam]; positivity
  have hlam_lt_one : lam < 1 := by
    rw [hlam, div_lt_one hSpos, hS]
    linarith [hαpos]
  have hmu_pos : 0 < 2 * lam - 1 := by
    rw [hlam]
    have h2 : 2 * ((β + γ) / S) - 1 = (β + γ - α) / S := by
      field_simp [hSne]; rw [hS]; ring
    rw [h2]
    exact div_pos (by linarith) hSpos
  -- distances QB and QC
  have hCB : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := by
    rw [eq_sub_iff_add_eq, vsub_add_vsub_cancel]
  have hBC' : B -ᵥ C = (B -ᵥ A) - (C -ᵥ A) := by
    rw [eq_sub_iff_add_eq, vsub_add_vsub_cancel]
  have hQBvec : Q -ᵥ B = (γ / (β + γ)) • (C -ᵥ B) := by
    rw [← vsub_sub_vsub_cancel_right Q B A, hQvec, hCB]
    rw [show β / (β + γ) = 1 - γ / (β + γ) by field_simp [hβγ]; ring]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hQCvec : Q -ᵥ C = (β / (β + γ)) • (B -ᵥ C) := by
    rw [← vsub_sub_vsub_cancel_right Q C A, hQvec, hBC']
    rw [show γ / (β + γ) = 1 - β / (β + γ) by field_simp [hβγ]; ring]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hCBnorm : ‖C -ᵥ B‖ = α := by
    rw [← dist_eq_norm_vsub, dist_comm, ← hα]
  have hQBval : dist Q B = γ * α / (β + γ) := by
    rw [dist_eq_norm_vsub, hQBvec, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < γ / (β + γ)), hCBnorm]
    ring
  have hQCval : dist Q C = β * α / (β + γ) := by
    rw [dist_eq_norm_vsub, hQCvec, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < β / (β + γ))]
    rw [show ‖B -ᵥ C‖ = α by rw [← dist_eq_norm_vsub, ← hα]]
    ring
  -- QA^2
  have hnormBA : ‖B -ᵥ A‖ = γ := by
    rw [← dist_eq_norm_vsub, dist_comm, ← hγ]
  have hnormCA : ‖C -ᵥ A‖ = β := by
    rw [← dist_eq_norm_vsub, ← hβ]
  have hinner : ⟪B -ᵥ A, C -ᵥ A⟫ = (β ^ 2 + γ ^ 2 - α ^ 2) / 2 := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, hnormBA,
      hnormCA]
    have h3 : ‖(B -ᵥ A) - (C -ᵥ A)‖ = α := by
      rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, ← hα]
    rw [h3]
    ring
  have hQA2 : dist Q A ^ 2 * (β + γ) ^ 2 = β * γ * ((β + γ) ^ 2 - α ^ 2) := by
    rw [dist_eq_norm_vsub, hQvec]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < β / (β + γ)),
      abs_of_pos (by positivity : (0 : ℝ) < γ / (β + γ)), hnormBA, hnormCA,
      real_inner_smul_left, real_inner_smul_right, hinner]
    field_simp [hβγ]
    ring
  have hQA2' : dist Q A ^ 2 = β * γ * ((β + γ) ^ 2 - α ^ 2) / (β + γ) ^ 2 := by
    field_simp [hβγ]
    linarith [hQA2]
  have hQAdist_pos : 0 < dist Q A := dist_pos.mpr hQA_ne
  have hQPdist_pos : 0 < dist Q P := dist_pos.mpr hQP_ne
  have hQAdist_ne : dist Q A ≠ 0 := hQAdist_pos.ne'
  have hQPdist_ne : dist Q P ≠ 0 := hQPdist_pos.ne'
  -- product QA * QP
  have hmul : dist Q A * dist Q P = α * α * β * γ / (β + γ) ^ 2 := by
    rw [hpow, hQBval, hQCval]
    field_simp [hβγ]
  -- P - Q is a positive multiple of Q - A
  have hSR : SameRay ℝ (Q -ᵥ A) (P -ᵥ Q) := hSbtw_AQP.wbtw.sameRay_vsub
  have hQA_vne : Q -ᵥ A ≠ 0 := by
    rw [vsub_ne_zero]; exact hQA_ne
  have hPQ_vne : P -ᵥ Q ≠ 0 := by
    rw [vsub_ne_zero]; exact hQP_ne.symm
  obtain ⟨r₁, r₂, hr₁, hr₂, hr_eq⟩ := hSR.exists_pos hQA_vne hPQ_vne
  have hPvec : P -ᵥ Q = (dist Q P / dist Q A) • (Q -ᵥ A) := by
    have hnorm : r₁ * dist Q A = r₂ * dist Q P := by
      have h := congrArg norm hr_eq
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr₁, abs_of_pos hr₂] at h
      have h1 : dist Q A = ‖Q -ᵥ A‖ := dist_eq_norm_vsub V Q A
      have h2 : dist Q P = ‖P -ᵥ Q‖ := by rw [dist_comm, dist_eq_norm_vsub]
      rw [h1, h2]
      exact h
    have hvec : P -ᵥ Q = (r₁ / r₂) • (Q -ᵥ A) := by
      rw [← smul_right_inj hr₂.ne']
      rw [smul_smul, mul_div_cancel₀ r₁ hr₂.ne']
      exact hr_eq.symm
    rw [hvec]
    congr 1
    field_simp [hr₂.ne']
    linarith [hnorm]
  -- A' - Q
  have hmuvec : (Equiv.pointReflection I A) -ᵥ Q = (2 * lam - 1) • (Q -ᵥ A) := by
    rw [Equiv.pointReflection_apply, vadd_vsub_assoc]
    have hIQ : I -ᵥ Q = (lam - 1) • (Q -ᵥ A) := by
      rw [← vsub_sub_vsub_cancel_right I Q A, hlamvec]
      module
    rw [hlamvec, hIQ, ← add_smul]
    congr 1
    ring
  have hA'dist : dist Q (Equiv.pointReflection I A) = (2 * lam - 1) * dist Q A := by
    rw [dist_comm, dist_eq_norm_vsub, hmuvec, norm_smul, Real.norm_eq_abs, abs_of_pos hmu_pos,
      ← dist_eq_norm_vsub]
  have hIdist : dist Q I = (1 - lam) * dist Q A := by
    have hIQ : I -ᵥ Q = (lam - 1) • (Q -ᵥ A) := by
      rw [← vsub_sub_vsub_cancel_right I Q A, hlamvec]
      module
    rw [dist_comm, dist_eq_norm_vsub, hIQ, norm_smul, Real.norm_eq_abs,
      abs_of_neg (by linarith : lam - 1 < 0), ← dist_eq_norm_vsub]
    ring
  have hkey : (2 * lam - 1) * (α * α * β * γ / (β + γ) ^ 2) =
      (1 - lam) ^ 2 * (β * γ * ((β + γ) ^ 2 - α ^ 2) / (β + γ) ^ 2) := by
    have h2lam : 2 * lam - 1 = (β + γ - α) / S := by
      rw [hlam]; field_simp [hSne]; rw [hS]; ring
    have h1lam : 1 - lam = α / S := by
      rw [hlam]; field_simp [hSne]; rw [hS]; ring
    rw [h2lam, h1lam]
    field_simp [hSne, hβγ]
    ring
  have hmetric : dist Q (Equiv.pointReflection I A) * dist Q P = (dist Q I) ^ 2 := by
    rw [hA'dist, hIdist, mul_assoc, hmul]
    have hsq : ((1 - lam) * dist Q A) ^ 2 = (1 - lam) ^ 2 * dist Q A ^ 2 := by ring
    rw [hsq, hQA2']
    exact hkey
  have hveceq : (Equiv.pointReflection I A) -ᵥ Q = ((2 * lam - 1) * dist Q A / dist Q P) • (P -ᵥ Q) := by
    rw [hmuvec, hPvec, smul_smul]
    congr 1
    field_simp [hQAdist_ne, hQPdist_ne]
  have hcpos : 0 < (2 * lam - 1) * dist Q A / dist Q P := by positivity
  have hA'not : (Equiv.pointReflection I A) ∉ line[ℝ, B, C] := by
    intro hmem
    have hdir : (Equiv.pointReflection I A) -ᵥ Q ∈ (line[ℝ, B, C]).direction :=
      AffineSubspace.vsub_mem_direction hmem hQBC
    rw [hmuvec] at hdir
    have hne : (2 * lam - 1) ≠ 0 := hmu_pos.ne'
    have hQA_dir : Q -ᵥ A ∈ (line[ℝ, B, C]).direction := by
      have h' := hdir
      rwa [Submodule.smul_mem_iff _ hne] at h'
    have hAQ_dir : A -ᵥ Q ∈ (line[ℝ, B, C]).direction := by
      rw [← neg_vsub_eq_vsub_rev]
      exact Submodule.neg_mem _ hQA_dir
    have hA_mem : A ∈ line[ℝ, B, C] := by
      have h' := AffineSubspace.vadd_mem_of_mem_direction hAQ_dir hQBC
      simpa using h'
    exact hA_not_BC hA_mem
  exact ⟨(2 * lam - 1) * dist Q A / dist Q P, hcpos, hveceq, hmetric, hA'not⟩
