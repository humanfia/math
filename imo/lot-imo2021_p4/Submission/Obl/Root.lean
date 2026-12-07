import ChallengeDeps
import Submission.Helpers
open IMO2021P4
open scoped EuclideanGeometry
open Affine EuclideanGeometry Module Real
open scoped Module.Oriented.Arbitrary Congruent RealInnerProductSpace
variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

namespace Submission.Obl.Root

/-- The line through `p` and `q` is the line through `q` and `p`. -/
theorem line_swap (p q : Pt) : line[ℝ, p, q] = line[ℝ, q, p] := by
  show affineSpan ℝ ({p, q} : Set Pt) = affineSpan ℝ ({q, p} : Set Pt)
  rw [Set.pair_comm]

/-- If `X` lies on both `line A B` and `line B C` and `X ≠ B`, then `A`, `B`, `C` are collinear. -/
theorem collinear_of_mem_line_of_mem_line {A B C X : Pt}
    (h1 : X ∈ line[ℝ, A, B]) (h2 : X ∈ line[ℝ, B, C]) (hXB : X ≠ B) :
    Collinear ℝ ({A, B, C} : Set Pt) := by
  have hline1 : line[ℝ, X, B] = line[ℝ, A, B] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne h1 (right_mem_affineSpan_pair ℝ A B) hXB
  have hline2 : line[ℝ, X, B] = line[ℝ, B, C] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne h2 (left_mem_affineSpan_pair ℝ B C) hXB
  have hABC : A ∈ line[ℝ, B, C] := by
    rw [← hline2, hline1]
    exact left_mem_affineSpan_pair ℝ A B
  exact collinear_insert_of_mem_affineSpan_pair hABC

/-- In a circle, supplementary inscribed angles subtend equal chords:
if `∠ I A X + ∠ I A Y = π` then `dist I X = dist I Y`. -/
theorem dist_eq_of_angle_add_angle_eq_pi {s : Sphere Pt} {A I X Y : Pt}
    (hA : A ∈ s) (hI : I ∈ s) (hX : X ∈ s) (hY : Y ∈ s)
    (hIA : I ≠ A) (hIX : I ≠ X) (hAX : A ≠ X) (hIY : I ≠ Y) (hAY : A ≠ Y)
    (hr : 0 < s.radius) (h : ∠ I A X + ∠ I A Y = π) : dist I X = dist I Y := by
  haveI : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  haveI : Module.Oriented ℝ V (Fin 2) := inferInstance
  have e1 : dist I X / |Real.Angle.sin (∡ I A X)| = 2 * s.radius :=
    Sphere.dist_div_sin_oangle_eq_two_mul_radius hI hA hX hIA hIX hAX
  have e2 : dist I Y / |Real.Angle.sin (∡ I A Y)| = 2 * s.radius :=
    Sphere.dist_div_sin_oangle_eq_two_mul_radius hI hA hY hIA hIY hAY
  have hs1 : |Real.Angle.sin (∡ I A X)| = Real.sin (∠ I A X) := by
    rw [← Real.Angle.sin_toReal,
      Real.abs_sin_eq_sin_abs_of_abs_le_pi (Real.Angle.abs_toReal_le_pi _),
      angle_eq_abs_oangle_toReal hIA hAX.symm]
  have hs2 : |Real.Angle.sin (∡ I A Y)| = Real.sin (∠ I A Y) := by
    rw [← Real.Angle.sin_toReal,
      Real.abs_sin_eq_sin_abs_of_abs_le_pi (Real.Angle.abs_toReal_le_pi _),
      angle_eq_abs_oangle_toReal hIA hAY.symm]
  have hsin : Real.sin (∠ I A X) = Real.sin (∠ I A Y) := by
    have hYX : ∠ I A Y = π - ∠ I A X := by linarith
    rw [hYX, Real.sin_pi_sub]
  have hR : (0 : ℝ) < 2 * s.radius := by linarith
  have hb1 : |Real.Angle.sin (∡ I A X)| ≠ 0 := by
    intro h0
    rw [h0, div_zero] at e1
    linarith
  have hb2 : |Real.Angle.sin (∡ I A Y)| ≠ 0 := by
    intro h0
    rw [h0, div_zero] at e2
    linarith
  rw [div_eq_iff hb1] at e1
  rw [div_eq_iff hb2] at e2
  rw [e1, e2, hs1, hs2, hsin]


/-- Auxiliary: if `B ∈ line A D`, then the hypotheses contradict `A, B, C` non-collinear. -/
theorem false_of_B_in_line_AD {A B C D M : Pt}
    (hAMC : Sbtw ℝ A M C) (hBMD : Sbtw ℝ B M D)
    (hB_AD : B ∈ line[ℝ, A, D])
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Pt)) : False := by
  have hBD : B ≠ D := by
    rintro rfl
    have hw : Wbtw ℝ B M B := hBMD.wbtw
    rw [wbtw_self_iff] at hw
    exact hBMD.ne_left hw
  have hlineBD : line[ℝ, B, D] = line[ℝ, A, D] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hB_AD (right_mem_affineSpan_pair ℝ A D) hBD
  have hM_AD : M ∈ line[ℝ, A, D] := by
    rw [← hlineBD]; exact hBMD.wbtw.mem_affineSpan
  have hM_AC : M ∈ line[ℝ, A, C] := hAMC.wbtw.mem_affineSpan
  have hMA : M ≠ A := hAMC.ne_left
  have f1 : line[ℝ, A, M] = line[ℝ, A, D] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (p₁ := A) (p₂ := M) (p₃ := A) (p₄ := D)
      (left_mem_affineSpan_pair ℝ A D) hM_AD hMA.symm
  have f2 : line[ℝ, A, M] = line[ℝ, A, C] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (p₁ := A) (p₂ := M) (p₃ := A) (p₄ := C)
      (left_mem_affineSpan_pair ℝ A C) hM_AC hMA.symm
  have hB_AC : B ∈ line[ℝ, A, C] := by rw [← f2, f1]; exact hB_AD
  exact hABC (by simpa [Set.insert_comm] using collinear_insert_of_mem_affineSpan_pair hB_AC)

/-- Auxiliary: if `D ∈ line B C`, then the hypotheses contradict `A, B, C` non-collinear. -/
theorem false_of_D_in_line_BC {A B C D M : Pt}
    (hAMC : Sbtw ℝ A M C) (hBMD : Sbtw ℝ B M D)
    (hD_BC : D ∈ line[ℝ, B, C])
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Pt)) : False := by
  have hBD : B ≠ D := by
    rintro rfl
    have hw : Wbtw ℝ B M B := hBMD.wbtw
    rw [wbtw_self_iff] at hw
    exact hBMD.ne_left hw
  have hlineBD : line[ℝ, B, D] = line[ℝ, B, C] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (p₁ := B) (p₂ := D) (p₃ := B) (p₄ := C)
      (left_mem_affineSpan_pair ℝ B C) hD_BC hBD
  have hM_BC : M ∈ line[ℝ, B, C] := by
    rw [← hlineBD]; exact hBMD.wbtw.mem_affineSpan
  have hM_AC : M ∈ line[ℝ, A, C] := hAMC.wbtw.mem_affineSpan
  have hMC : M ≠ C := hAMC.ne_right
  have f1 : line[ℝ, M, C] = line[ℝ, B, C] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (p₁ := M) (p₂ := C) (p₃ := B) (p₄ := C)
      hM_BC (right_mem_affineSpan_pair ℝ B C) hMC
  have f2 : line[ℝ, M, C] = line[ℝ, A, C] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (p₁ := M) (p₂ := C) (p₃ := A) (p₄ := C)
      hM_AC (right_mem_affineSpan_pair ℝ A C) hMC
  have hA_BC : A ∈ line[ℝ, B, C] := by rw [← f1, f2]; exact left_mem_affineSpan_pair ℝ A C
  exact hABC (collinear_insert_of_mem_affineSpan_pair hA_BC)

/-- The incircle radius is nonzero. -/
theorem radius_ne_zero {A B C D I : Pt} {Γ : Sphere Pt}
    (hcenter : Γ.center = I)
    (hAB : ∃ P : Pt, Wbtw ℝ A P B ∧ Γ.IsTangentAt P line[ℝ, A, B])
    (hDA : ∃ S : Pt, Wbtw ℝ D S A ∧ Γ.IsTangentAt S line[ℝ, D, A])
    (hdiag : ∃ M : Pt, Sbtw ℝ A M C ∧ Sbtw ℝ B M D)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Pt))
    (hAI : A ≠ I) : Γ.radius ≠ 0 := by
  obtain ⟨P, -, hP_tan⟩ := hAB
  obtain ⟨S, -, hS_tan⟩ := hDA
  obtain ⟨M, hAMC, hBMD⟩ := hdiag
  intro h0
  have hsub : ∀ q ∈ Γ, q = I := by
    intro q hq
    rw [EuclideanGeometry.mem_sphere] at hq
    rw [hcenter, h0] at hq
    exact dist_eq_zero.1 hq
  have hPI : P = I := hsub P hP_tan.mem_sphere
  have hSI : S = I := hsub S hS_tan.mem_sphere
  have hI_AB : I ∈ line[ℝ, A, B] := by rw [← hPI]; exact hP_tan.mem_space
  have hI_DA : I ∈ line[ℝ, D, A] := by rw [← hSI]; exact hS_tan.mem_space
  have e1 : line[ℝ, A, I] = line[ℝ, A, B] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ A B) hI_AB hAI
  have e2 : line[ℝ, A, I] = line[ℝ, D, A] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ D A) hI_DA hAI
  have hB_DA : B ∈ line[ℝ, D, A] := by rw [← e2, e1]; exact right_mem_affineSpan_pair ℝ A B
  have hB_AD : B ∈ line[ℝ, A, D] := by
    show B ∈ line[ℝ, A, D]
    rw [show line[ℝ, D, A] = line[ℝ, A, D] from by
      show affineSpan ℝ ({D, A} : Set Pt) = affineSpan ℝ ({A, D} : Set Pt)
      rw [Set.pair_comm]] at hB_DA
    exact hB_DA
  exact false_of_B_in_line_AD hAMC hBMD hB_AD hABC


/-- The tangency points on the two sides through `A` are distinct from `A`. -/
theorem tangency_ne_A {A B C D I P S M : Pt} {Γ : Sphere Pt}
    (hcenter : Γ.center = I)
    (hP_tan : Γ.IsTangentAt P line[ℝ, A, B])
    (hS_tan : Γ.IsTangentAt S line[ℝ, D, A])
    (hAI : A ≠ I) (hAB : A ≠ B) (hDA : D ≠ A) (hrad : Γ.radius ≠ 0)
    (hAMC : Sbtw ℝ A M C) (hBMD : Sbtw ℝ B M D)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Pt)) : P ≠ A ∧ S ≠ A := by
  have hcontra : P = A → False := by
    intro hPA
    have hAΓ : A ∈ Γ := hPA ▸ hP_tan.mem_sphere
    have hSA : S = A :=
      ((hS_tan.mem_and_mem_iff_eq (q := A)).1 ⟨hAΓ, right_mem_affineSpan_pair ℝ D A⟩).symm
    have hP_tan' : Γ.IsTangentAt A line[ℝ, A, B] := by rw [hPA] at hP_tan; exact hP_tan
    have hS_tan' : Γ.IsTangentAt A line[ℝ, D, A] := by rw [hSA] at hS_tan; exact hS_tan
    have hfr1 : Module.finrank ℝ (line[ℝ, A, B]).direction + 1 = Module.finrank ℝ V := by
      show Module.finrank ℝ (affineSpan ℝ ({A, B} : Set Pt)).direction + 1 =
        Module.finrank ℝ V
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 hAB)]
      have h2 : Module.finrank ℝ V = 2 := Fact.out
      omega
    have hfr2 : Module.finrank ℝ (line[ℝ, D, A]).direction + 1 = Module.finrank ℝ V := by
      show Module.finrank ℝ (affineSpan ℝ ({D, A} : Set Pt)).direction + 1 =
        Module.finrank ℝ V
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 hDA)]
      have h2 : Module.finrank ℝ V = 2 := Fact.out
      omega
    have e1 : line[ℝ, A, B] = Γ.orthRadius A :=
      hP_tan'.eq_orthRadius_of_finrank_add_one_eq hrad hfr1
    have e2 : line[ℝ, D, A] = Γ.orthRadius A :=
      hS_tan'.eq_orthRadius_of_finrank_add_one_eq hrad hfr2
    have hB_DA : B ∈ line[ℝ, D, A] := by rw [e2, ← e1]; exact right_mem_affineSpan_pair ℝ A B
    have hB_AD : B ∈ line[ℝ, A, D] := by
      rw [show line[ℝ, D, A] = line[ℝ, A, D] from by
        show affineSpan ℝ ({D, A} : Set Pt) = affineSpan ℝ ({A, D} : Set Pt)
        rw [Set.pair_comm]] at hB_DA
      exact hB_DA
    exact false_of_B_in_line_AD hAMC hBMD hB_AD hABC
  constructor
  · exact hcontra
  · intro hSA
    have hAΓ : A ∈ Γ := hSA ▸ hS_tan.mem_sphere
    have hPA : P = A :=
      ((hP_tan.mem_and_mem_iff_eq (q := A)).1 ⟨hAΓ, left_mem_affineSpan_pair ℝ A B⟩).symm
    exact hcontra hPA

/-- The tangency points on the two sides through `C` are distinct from `C`. -/
theorem tangency_ne_C {A B C D I Q R M : Pt} {Γ : Sphere Pt}
    (hcenter : Γ.center = I)
    (hQ_tan : Γ.IsTangentAt Q line[ℝ, B, C])
    (hR_tan : Γ.IsTangentAt R line[ℝ, C, D])
    (hCI : C ≠ I) (hCB : C ≠ B) (hCD : C ≠ D) (hrad : Γ.radius ≠ 0)
    (hAMC : Sbtw ℝ A M C) (hBMD : Sbtw ℝ B M D)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Pt)) : Q ≠ C ∧ R ≠ C := by
  have hcontra : Q = C → False := by
    intro hQC
    have hCΓ : C ∈ Γ := hQC ▸ hQ_tan.mem_sphere
    have hRC : R = C :=
      ((hR_tan.mem_and_mem_iff_eq (q := C)).1 ⟨hCΓ, left_mem_affineSpan_pair ℝ C D⟩).symm
    have hQ_tan' : Γ.IsTangentAt C line[ℝ, B, C] := by rw [hQC] at hQ_tan; exact hQ_tan
    have hR_tan' : Γ.IsTangentAt C line[ℝ, C, D] := by rw [hRC] at hR_tan; exact hR_tan
    have hfr1 : Module.finrank ℝ (line[ℝ, B, C]).direction + 1 = Module.finrank ℝ V := by
      show Module.finrank ℝ (affineSpan ℝ ({B, C} : Set Pt)).direction + 1 =
        Module.finrank ℝ V
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 hCB.symm)]
      have h2 : Module.finrank ℝ V = 2 := Fact.out
      omega
    have hfr2 : Module.finrank ℝ (line[ℝ, C, D]).direction + 1 = Module.finrank ℝ V := by
      show Module.finrank ℝ (affineSpan ℝ ({C, D} : Set Pt)).direction + 1 =
        Module.finrank ℝ V
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 hCD)]
      have h2 : Module.finrank ℝ V = 2 := Fact.out
      omega
    have e1 : line[ℝ, B, C] = Γ.orthRadius C :=
      hQ_tan'.eq_orthRadius_of_finrank_add_one_eq hrad hfr1
    have e2 : line[ℝ, C, D] = Γ.orthRadius C :=
      hR_tan'.eq_orthRadius_of_finrank_add_one_eq hrad hfr2
    have hD_BC : D ∈ line[ℝ, B, C] := by rw [e1, ← e2]; exact right_mem_affineSpan_pair ℝ C D
    exact false_of_D_in_line_BC hAMC hBMD hD_BC hABC
  constructor
  · exact hcontra
  · intro hRC
    have hCΓ : C ∈ Γ := hRC ▸ hR_tan.mem_sphere
    have hQC : Q = C :=
      ((hQ_tan.mem_and_mem_iff_eq (q := C)).1 ⟨hCΓ, right_mem_affineSpan_pair ℝ B C⟩).symm
    exact hcontra hQC

/-- `AI` bisects the angle `DAB`. -/
theorem angle_bisector_A {A B D I P S : Pt} {Γ : Sphere Pt}
    (hcenter : Γ.center = I)
    (hP_tan : Γ.IsTangentAt P line[ℝ, A, B])
    (hS_tan : Γ.IsTangentAt S line[ℝ, D, A])
    (hP_btw : Wbtw ℝ A P B) (hS_btw : Wbtw ℝ D S A)
    (hP_ne_A : P ≠ A) (hS_ne_A : S ≠ A) : ∠ I A B = ∠ I A D := by
  have hAP : dist A P = dist A S :=
    hP_tan.dist_eq_of_mem_of_mem hS_tan (left_mem_affineSpan_pair ℝ A B)
      (right_mem_affineSpan_pair ℝ D A)
  have hIP : dist I P = Γ.radius := by
    have h := hP_tan.mem_sphere
    rw [EuclideanGeometry.mem_sphere] at h
    rw [hcenter] at h
    rw [dist_comm]; exact h
  have hIS : dist I S = Γ.radius := by
    have h := hS_tan.mem_sphere
    rw [EuclideanGeometry.mem_sphere] at h
    rw [hcenter] at h
    rw [dist_comm]; exact h
  have hcong : (![A, I, P] : Fin 3 → Pt) ≅ ![A, I, S] :=
    side_side_side (by simp) (by rw [hIP, hIS])
      (by rw [dist_comm P A, dist_comm S A]; exact hAP)
  have hangle : ∠ I A P = ∠ I A S := angle_eq_of_congruent hcong 1 0 2
  have h1 : ∠ I A P = ∠ I A B := Wbtw.angle_eq_right I hP_btw hP_ne_A
  have h2 : ∠ I A S = ∠ I A D := Wbtw.angle_eq_right I hS_btw.symm hS_ne_A
  rw [← h1, hangle, h2]

/-- `CI` bisects the angle `BCD`. -/
theorem angle_bisector_C {B C D I Q R : Pt} {Γ : Sphere Pt}
    (hcenter : Γ.center = I)
    (hQ_tan : Γ.IsTangentAt Q line[ℝ, B, C])
    (hR_tan : Γ.IsTangentAt R line[ℝ, C, D])
    (hQ_btw : Wbtw ℝ B Q C) (hR_btw : Wbtw ℝ C R D)
    (hQ_ne_C : Q ≠ C) (hR_ne_C : R ≠ C) : ∠ I C B = ∠ I C D := by
  have hCQ : dist C Q = dist C R :=
    hQ_tan.dist_eq_of_mem_of_mem hR_tan (right_mem_affineSpan_pair ℝ B C)
      (left_mem_affineSpan_pair ℝ C D)
  have hIQ : dist I Q = Γ.radius := by
    have h := hQ_tan.mem_sphere
    rw [EuclideanGeometry.mem_sphere] at h
    rw [hcenter] at h
    rw [dist_comm]; exact h
  have hIR : dist I R = Γ.radius := by
    have h := hR_tan.mem_sphere
    rw [EuclideanGeometry.mem_sphere] at h
    rw [hcenter] at h
    rw [dist_comm]; exact h
  have hcong : (![C, I, Q] : Fin 3 → Pt) ≅ ![C, I, R] :=
    side_side_side (by simp) (by rw [hIQ, hIR])
      (by rw [dist_comm Q C, dist_comm R C]; exact hCQ)
  have hangle : ∠ I C Q = ∠ I C R := angle_eq_of_congruent hcong 1 0 2
  have h1 : ∠ I C Q = ∠ I C B := Wbtw.angle_eq_right I hQ_btw.symm hQ_ne_C
  have h2 : ∠ I C R = ∠ I C D := Wbtw.angle_eq_right I hR_btw hR_ne_C
  rw [← h1, hangle, h2]


/-- `I` is not on a tangent line to the circle `Γ` of nonzero radius. -/
theorem I_not_mem_line {A B I P : Pt} {Γ : Sphere Pt}
    (hcenter : Γ.center = I) (hP_tan : Γ.IsTangentAt P line[ℝ, A, B])
    (hrad : Γ.radius ≠ 0) : I ∉ line[ℝ, A, B] := by
  intro hI
  have h := hP_tan.dist_sq_eq_of_mem (q := I) hI
  rw [hcenter] at h
  rw [dist_self] at h
  have h2 : Γ.radius = 0 := by nlinarith [sq_nonneg Γ.radius, sq_nonneg (dist I P)]
  exact hrad h2

/-- In a real inner product space of dimension two, a nonzero vector orthogonal to `u ≠ 0`
spans the orthogonal complement of `u`. -/
theorem orth_complement_eq_span {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (h : ⟪u, w⟫ = 0) :
    (ℝ ∙ u)ᗮ = ℝ ∙ w := by
  haveI : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  have hle : ℝ ∙ w ≤ (ℝ ∙ u)ᗮ := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact h
  have hfin1 : Module.finrank ℝ (ℝ ∙ w) = 1 := finrank_span_singleton hw
  have hfin2 : Module.finrank ℝ ((ℝ ∙ u)ᗮ) = 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (E := V) (ℝ ∙ u)
    rw [finrank_span_singleton hu] at h1
    have h2 : Module.finrank ℝ V = 2 := Fact.out
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin1, hfin2])).symm

/-- The direction of the perpendicular bisector of `XY` is spanned by `I -ᵥ O` when `I` and `O`
are both equidistant from `X` and `Y`. -/
theorem direction_perpBisector_eq {X Y I O : Pt}
    (hXY : Y ≠ X) (hOI : I ≠ O)
    (hI : I ∈ AffineSubspace.perpBisector X Y) (hO : O ∈ AffineSubspace.perpBisector X Y) :
    (AffineSubspace.perpBisector X Y).direction = ℝ ∙ (I -ᵥ O) := by
  rw [AffineSubspace.direction_perpBisector]
  have hinner : ⟪Y -ᵥ X, I -ᵥ O⟫ = 0 := by
    have h1 : ⟪Y -ᵥ X, I -ᵥ midpoint ℝ X Y⟫ = 0 :=
      (AffineSubspace.mem_perpBisector_iff_inner_eq_zero').1 hI
    have h2 : ⟪Y -ᵥ X, O -ᵥ midpoint ℝ X Y⟫ = 0 :=
      (AffineSubspace.mem_perpBisector_iff_inner_eq_zero').1 hO
    have hv : I -ᵥ O = (I -ᵥ midpoint ℝ X Y) - (O -ᵥ midpoint ℝ X Y) :=
      (vsub_sub_vsub_cancel_right I O (midpoint ℝ X Y)).symm
    rw [hv, inner_sub_right, h1, h2, sub_zero]
  exact orth_complement_eq_span (vsub_ne_zero.2 hXY) (vsub_ne_zero.2 hOI) hinner

end Submission.Obl.Root

namespace Submission

open Submission.Obl.Root

theorem result {A B C D I X Y Z T : Pt} {Γ : Sphere Pt}
    (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C])
    (diagonals_cross : ∃ M : Pt, Sbtw ℝ A M C ∧ Sbtw ℝ B M D)
    (center_eq_I : Γ.center = I)
    (tangent_AB : ∃ K : Pt, Wbtw ℝ A K B ∧ Γ.IsTangentAt K line[ℝ, A, B])
    (tangent_BC : ∃ K : Pt, Wbtw ℝ B K C ∧ Γ.IsTangentAt K line[ℝ, B, C])
    (tangent_CD : ∃ K : Pt, Wbtw ℝ C K D ∧ Γ.IsTangentAt K line[ℝ, C, D])
    (tangent_DA : ∃ K : Pt, Wbtw ℝ D K A ∧ Γ.IsTangentAt K line[ℝ, D, A])
    (affineIndependent_AIC : AffineIndependent ℝ ![A, I, C])
    (X_mem_Ω : X ∈ (⟨_, affineIndependent_AIC⟩ : Triangle ℝ Pt).circumsphere)
    (sbtw_B_A_X : Sbtw ℝ B A X)
    (Z_mem_Ω : Z ∈ (⟨_, affineIndependent_AIC⟩ : Triangle ℝ Pt).circumsphere)
    (sbtw_B_C_Z : Sbtw ℝ B C Z)
    (Y_mem_Ω : Y ∈ (⟨_, affineIndependent_AIC⟩ : Triangle ℝ Pt).circumsphere)
    (sbtw_A_D_Y : Sbtw ℝ A D Y)
    (T_mem_Ω : T ∈ (⟨_, affineIndependent_AIC⟩ : Triangle ℝ Pt).circumsphere)
    (sbtw_C_D_T : Sbtw ℝ C D T) :
    dist A D + dist D T + dist T X + dist X A = dist C D + dist D Y + dist Y Z + dist Z C := by
  obtain ⟨P, hP_btw, hP_tan⟩ := tangent_AB
  obtain ⟨Q, hQ_btw, hQ_tan⟩ := tangent_BC
  obtain ⟨R, hR_btw, hR_tan⟩ := tangent_CD
  obtain ⟨S, hS_btw, hS_tan⟩ := tangent_DA
  obtain ⟨M, hAMC, hBMD⟩ := diagonals_cross
  haveI : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  -- equal tangent lengths from each vertex
  have hAP : dist A P = dist A S :=
    hP_tan.dist_eq_of_mem_of_mem hS_tan (left_mem_affineSpan_pair ℝ A B)
      (right_mem_affineSpan_pair ℝ D A)
  have hCQ : dist C Q = dist C R :=
    hQ_tan.dist_eq_of_mem_of_mem hR_tan (right_mem_affineSpan_pair ℝ B C)
      (left_mem_affineSpan_pair ℝ C D)
  have hDR : dist D R = dist D S :=
    hR_tan.dist_eq_of_mem_of_mem hS_tan (right_mem_affineSpan_pair ℝ C D)
      (left_mem_affineSpan_pair ℝ D A)
  -- non-collinearity and distinctness
  have hABC : ¬ Collinear ℝ ({A, B, C} : Set Pt) :=
    affineIndependent_iff_not_collinear_set.1 affineIndependent_ABC
  have hAIC : ¬ Collinear ℝ ({A, I, C} : Set Pt) :=
    affineIndependent_iff_not_collinear_set.1 affineIndependent_AIC
  have hA_ne_B : A ≠ B := ne₁₂_of_not_collinear hABC
  have hA_ne_C : A ≠ C := ne₁₃_of_not_collinear hABC
  have hB_ne_C : B ≠ C := ne₂₃_of_not_collinear hABC
  have hA_ne_I : A ≠ I := ne₁₂_of_not_collinear hAIC
  have hC_ne_I : C ≠ I := (ne₂₃_of_not_collinear hAIC).symm
  have hD_ne_A : D ≠ A := sbtw_A_D_Y.ne_left
  have hA_ne_D : A ≠ D := sbtw_A_D_Y.left_ne
  have hC_ne_D : C ≠ D := sbtw_C_D_T.left_ne
  have hC_ne_B : C ≠ B := sbtw_B_C_Z.ne_left
  have hA_ne_X : A ≠ X := sbtw_B_A_X.ne_right
  have hC_ne_Z : C ≠ Z := sbtw_B_C_Z.ne_right
  have hA_ne_Y : A ≠ Y := by
    rintro rfl
    have hw : Wbtw ℝ A D A := sbtw_A_D_Y.wbtw
    rw [wbtw_self_iff] at hw
    exact sbtw_A_D_Y.ne_left hw
  have hC_ne_T : C ≠ T := by
    rintro rfl
    have hw : Wbtw ℝ C D C := sbtw_C_D_T.wbtw
    rw [wbtw_self_iff] at hw
    exact sbtw_C_D_T.ne_left hw
  -- the circle Ω
  set Ω : Sphere Pt := (⟨![A, I, C], affineIndependent_AIC⟩ : Triangle ℝ Pt).circumsphere with hΩdef
  have hA_Ω : A ∈ Ω := by
    have := (⟨![A, I, C], affineIndependent_AIC⟩ : Triangle ℝ Pt).mem_circumsphere 0
    simpa [Ω] using this
  have hI_Ω : I ∈ Ω := by
    have := (⟨![A, I, C], affineIndependent_AIC⟩ : Triangle ℝ Pt).mem_circumsphere 1
    simpa [Ω] using this
  have hC_Ω : C ∈ Ω := by
    have := (⟨![A, I, C], affineIndependent_AIC⟩ : Triangle ℝ Pt).mem_circumsphere 2
    simpa [Ω] using this
  have hX_Ω : X ∈ Ω := by simpa [Ω] using X_mem_Ω
  have hY_Ω : Y ∈ Ω := by simpa [Ω] using Y_mem_Ω
  have hZ_Ω : Z ∈ Ω := by simpa [Ω] using Z_mem_Ω
  have hT_Ω : T ∈ Ω := by simpa [Ω] using T_mem_Ω
  -- radius of the incircle is nonzero
  have hrad : Γ.radius ≠ 0 :=
    radius_ne_zero center_eq_I ⟨P, hP_btw, hP_tan⟩ ⟨S, hS_btw, hS_tan⟩ ⟨M, hAMC, hBMD⟩
      hABC hA_ne_I
  -- tangency points are not the vertices
  have hPA : P ≠ A ∧ S ≠ A :=
    tangency_ne_A center_eq_I hP_tan hS_tan hA_ne_I hA_ne_B hD_ne_A hrad hAMC hBMD hABC
  have hQC : Q ≠ C ∧ R ≠ C :=
    tangency_ne_C center_eq_I hQ_tan hR_tan hC_ne_I hC_ne_B hC_ne_D hrad hAMC hBMD hABC
  -- angle bisectors
  have hbisA : ∠ I A B = ∠ I A D :=
    angle_bisector_A center_eq_I hP_tan hS_tan hP_btw hS_btw hPA.1 hPA.2
  have hbisC : ∠ I C B = ∠ I C D :=
    angle_bisector_C center_eq_I hQ_tan hR_tan hQ_btw hR_btw hQC.1 hQC.2
  -- membership on the side lines
  have hX_lineAB : X ∈ line[ℝ, A, B] := by
    have h := sbtw_B_A_X.wbtw.right_mem_affineSpan_of_left_ne sbtw_B_A_X.left_ne
    rwa [line_swap B A] at h
  have hY_lineAD : Y ∈ line[ℝ, A, D] :=
    sbtw_A_D_Y.wbtw.right_mem_affineSpan_of_left_ne sbtw_A_D_Y.left_ne
  have hY_lineDA : Y ∈ line[ℝ, D, A] := by rwa [line_swap D A]
  have hZ_lineBC : Z ∈ line[ℝ, B, C] :=
    sbtw_B_C_Z.wbtw.right_mem_affineSpan_of_left_ne sbtw_B_C_Z.left_ne
  have hT_lineCD : T ∈ line[ℝ, C, D] :=
    sbtw_C_D_T.wbtw.right_mem_affineSpan_of_left_ne sbtw_C_D_T.left_ne
  -- supplementary angles at A and C
  have h_IAX : ∠ I A X = π - ∠ I A B := by
    have h := angle_add_angle_eq_pi_of_angle_eq_pi I sbtw_B_A_X.angle₁₂₃_eq_pi
    linarith
  have h_IAY : ∠ I A Y = ∠ I A D :=
    (angle_eq_angle_of_angle_eq_pi I sbtw_A_D_Y.angle₁₂₃_eq_pi).symm
  have hsumA : ∠ I A X + ∠ I A Y = π := by
    rw [h_IAX, h_IAY, ← hbisA]
    ring
  have h_ICZ : ∠ I C Z = π - ∠ I C B := by
    have h := angle_add_angle_eq_pi_of_angle_eq_pi I sbtw_B_C_Z.angle₁₂₃_eq_pi
    linarith
  have h_ICT : ∠ I C T = ∠ I C D :=
    (angle_eq_angle_of_angle_eq_pi I sbtw_C_D_T.angle₁₂₃_eq_pi).symm
  have hsumC : ∠ I C Z + ∠ I C T = π := by
    rw [h_ICZ, h_ICT, ← hbisC]
    ring
  -- I is not on any side line
  have hI_not_AB : I ∉ line[ℝ, A, B] := I_not_mem_line center_eq_I hP_tan hrad
  have hI_not_DA : I ∉ line[ℝ, D, A] := I_not_mem_line center_eq_I hS_tan hrad
  have hI_not_AD : I ∉ line[ℝ, A, D] := by rwa [line_swap D A] at hI_not_DA
  have hI_not_BC : I ∉ line[ℝ, B, C] := I_not_mem_line center_eq_I hQ_tan hrad
  have hI_not_CD : I ∉ line[ℝ, C, D] := I_not_mem_line center_eq_I hR_tan hrad
  have hIX : I ≠ X := fun h => hI_not_AB (by rw [h]; exact hX_lineAB)
  have hIY : I ≠ Y := fun h => hI_not_AD (by rw [h]; exact hY_lineAD)
  have hIZ : I ≠ Z := fun h => hI_not_BC (by rw [h]; exact hZ_lineBC)
  have hIT : I ≠ T := fun h => hI_not_CD (by rw [h]; exact hT_lineCD)
  -- radius of Ω is positive
  have hΩrad_ne : Ω.radius ≠ 0 := by
    intro h0
    have hA : dist A Ω.center = Ω.radius := EuclideanGeometry.mem_sphere.1 hA_Ω
    have hI : dist I Ω.center = Ω.radius := EuclideanGeometry.mem_sphere.1 hI_Ω
    rw [h0] at hA hI
    exact hA_ne_I ((dist_eq_zero.1 hA).trans (dist_eq_zero.1 hI).symm)
  have hΩrad_pos : 0 < Ω.radius :=
    lt_of_le_of_ne (Sphere.radius_nonneg_of_mem hA_Ω) hΩrad_ne.symm
  -- chord equalities
  have hIXY : dist I X = dist I Y :=
    dist_eq_of_angle_add_angle_eq_pi hA_Ω hI_Ω hX_Ω hY_Ω hA_ne_I.symm hIX hA_ne_X hIY hA_ne_Y
      hΩrad_pos hsumA
  have hITZ : dist I T = dist I Z :=
    (dist_eq_of_angle_add_angle_eq_pi hC_Ω hI_Ω hZ_Ω hT_Ω hC_ne_I.symm hIZ hC_ne_Z hIT hC_ne_T
      hΩrad_pos hsumC).symm
  -- the centre of Ω is not I
  have hO_ne_I : Ω.center ≠ I := by
    intro hOI
    apply hΩrad_ne
    have hI : dist I Ω.center = Ω.radius := EuclideanGeometry.mem_sphere.1 hI_Ω
    rw [hOI, dist_self] at hI
    exact hI.symm
  -- lines AB and AD are distinct, likewise BC and CD
  have hAB_ne_AD : line[ℝ, A, B] ≠ line[ℝ, A, D] := by
    intro h
    have hD : D ∈ line[ℝ, A, B] := by rw [h]; exact right_mem_affineSpan_pair ℝ A D
    have hline : line[ℝ, A, D] = line[ℝ, A, B] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (p₁ := A) (p₂ := D) (p₃ := A) (p₄ := B)
        (left_mem_affineSpan_pair ℝ A B) hD hA_ne_D
    have hB_AD : B ∈ line[ℝ, A, D] := by rw [hline]; exact right_mem_affineSpan_pair ℝ A B
    exact false_of_B_in_line_AD hAMC hBMD hB_AD hABC
  have hBC_ne_CD : line[ℝ, B, C] ≠ line[ℝ, C, D] := by
    intro h
    have hD : D ∈ line[ℝ, B, C] := by rw [h]; exact right_mem_affineSpan_pair ℝ C D
    exact false_of_D_in_line_BC hAMC hBMD hD hABC
  -- X ≠ Y and Z ≠ T
  have hY_ne_X : Y ≠ X := by
    intro hYX
    have hX_AD : X ∈ line[ℝ, A, D] := by rw [← hYX]; exact hY_lineAD
    have hX_eq_A : X = A := by
      by_contra hXA
      have e1 : line[ℝ, A, X] = line[ℝ, A, B] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (p₁ := A) (p₂ := X) (p₃ := A) (p₄ := B)
          (left_mem_affineSpan_pair ℝ A B) hX_lineAB (Ne.symm hXA)
      have e2 : line[ℝ, A, X] = line[ℝ, A, D] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (p₁ := A) (p₂ := X) (p₃ := A) (p₄ := D)
          (left_mem_affineSpan_pair ℝ A D) hX_AD (Ne.symm hXA)
      exact hAB_ne_AD (e1.symm.trans e2)
    exact hA_ne_X hX_eq_A.symm
  have hZ_ne_T : Z ≠ T := by
    intro hZT
    have hT_BC : T ∈ line[ℝ, B, C] := by rw [← hZT]; exact hZ_lineBC
    have hT_eq_C : T = C := by
      by_contra hTC
      have e1 : line[ℝ, C, T] = line[ℝ, B, C] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (p₁ := C) (p₂ := T) (p₃ := B) (p₄ := C)
          (right_mem_affineSpan_pair ℝ B C) hT_BC (Ne.symm hTC)
      have e2 : line[ℝ, C, T] = line[ℝ, C, D] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (p₁ := C) (p₂ := T) (p₃ := C) (p₄ := D)
          (left_mem_affineSpan_pair ℝ C D) hT_lineCD (Ne.symm hTC)
      exact hBC_ne_CD (e1.symm.trans e2)
    exact hC_ne_Z (hT_eq_C.symm.trans hZT.symm)
  -- perpendicular bisectors
  have hO_XY : Ω.center ∈ AffineSubspace.perpBisector X Y := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm Ω.center X,
      dist_comm Ω.center Y]
    exact (EuclideanGeometry.mem_sphere.1 hX_Ω).trans (EuclideanGeometry.mem_sphere.1 hY_Ω).symm
  have hI_XY : I ∈ AffineSubspace.perpBisector X Y := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact hIXY
  have hO_TZ : Ω.center ∈ AffineSubspace.perpBisector T Z := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm Ω.center T,
      dist_comm Ω.center Z]
    exact (EuclideanGeometry.mem_sphere.1 hT_Ω).trans (EuclideanGeometry.mem_sphere.1 hZ_Ω).symm
  have hI_TZ : I ∈ AffineSubspace.perpBisector T Z := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact hITZ
  have hdirXY : (AffineSubspace.perpBisector X Y).direction = ℝ ∙ (I -ᵥ Ω.center) :=
    direction_perpBisector_eq hY_ne_X hO_ne_I.symm hI_XY hO_XY
  have hdirTZ : (AffineSubspace.perpBisector T Z).direction = ℝ ∙ (I -ᵥ Ω.center) :=
    direction_perpBisector_eq hZ_ne_T hO_ne_I.symm hI_TZ hO_TZ
  have hL : AffineSubspace.perpBisector X Y = AffineSubspace.perpBisector T Z :=
    (AffineSubspace.eq_iff_direction_eq_of_mem hO_XY hO_TZ).2 (by rw [hdirXY, hdirTZ])
  -- TX = YZ
  have hTX_YZ : dist T X = dist Y Z := by
    have key : dist T X =
        dist (EuclideanGeometry.reflection (AffineSubspace.perpBisector X Y) T)
          (EuclideanGeometry.reflection (AffineSubspace.perpBisector X Y) X) :=
      (AffineIsometryEquiv.dist_map
        (EuclideanGeometry.reflection (AffineSubspace.perpBisector X Y)) T X).symm
    have hreflT : EuclideanGeometry.reflection (AffineSubspace.perpBisector X Y) T = Z := by
      rw [eq_reflection_of_eq_subspace hL T]
      exact reflection_perpBisector_left T Z
    rw [key, hreflT, reflection_perpBisector_left, dist_comm]
  -- Pythagoras in the tangency triangles
  have hXP_sq : dist X P ^ 2 = dist X I ^ 2 - Γ.radius ^ 2 := by
    have h := hP_tan.dist_sq_eq_of_mem (q := X) hX_lineAB
    rw [center_eq_I] at h
    linarith
  have hYS_sq : dist Y S ^ 2 = dist Y I ^ 2 - Γ.radius ^ 2 := by
    have h := hS_tan.dist_sq_eq_of_mem (q := Y) hY_lineDA
    rw [center_eq_I] at h
    linarith
  have hTR_sq : dist T R ^ 2 = dist T I ^ 2 - Γ.radius ^ 2 := by
    have h := hR_tan.dist_sq_eq_of_mem (q := T) hT_lineCD
    rw [center_eq_I] at h
    linarith
  have hZQ_sq : dist Z Q ^ 2 = dist Z I ^ 2 - Γ.radius ^ 2 := by
    have h := hQ_tan.dist_sq_eq_of_mem (q := Z) hZ_lineBC
    rw [center_eq_I] at h
    linarith
  have hXP_YS : dist X P = dist Y S := by
    have hsq : dist X P ^ 2 = dist Y S ^ 2 := by
      rw [hXP_sq, hYS_sq, dist_comm X I, dist_comm Y I, hIXY]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 hsq
  have hTR_ZQ : dist T R = dist Z Q := by
    have hsq : dist T R ^ 2 = dist Z Q ^ 2 := by
      rw [hTR_sq, hZQ_sq, dist_comm T I, dist_comm Z I, hITZ]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 hsq
  -- betweenness bookkeeping
  have hw_PAX : Wbtw ℝ P A X := Wbtw.trans_left_right sbtw_B_A_X.wbtw hP_btw.symm
  have hw_SDY : Wbtw ℝ S D Y := Wbtw.trans_left_right sbtw_A_D_Y.wbtw hS_btw.symm
  have hw_QCZ : Wbtw ℝ Q C Z := Wbtw.trans_left_right sbtw_B_C_Z.wbtw hQ_btw
  have hw_RDT : Wbtw ℝ R D T := Wbtw.trans_left_right sbtw_C_D_T.wbtw hR_btw
  have hXAP : dist X P = dist X A + dist A P := hw_PAX.symm.dist_add_dist.symm
  have hYDS : dist Y S = dist Y D + dist D S := hw_SDY.symm.dist_add_dist.symm
  have hZCQ : dist Z Q = dist Z C + dist C Q := hw_QCZ.symm.dist_add_dist.symm
  have hTDR : dist T R = dist T D + dist D R := hw_RDT.symm.dist_add_dist.symm
  have hAD' : dist A D = dist A S + dist S D := hS_btw.symm.dist_add_dist.symm
  have hCD' : dist C D = dist C R + dist R D := hR_btw.dist_add_dist.symm
  have h2 : dist T R = dist D T + dist D R := by rw [hTDR, dist_comm T D]
  have h5 : dist Y S = dist D Y + dist D S := by rw [hYDS, dist_comm Y D]
  have h8 : dist R D = dist D S := by rw [dist_comm R D]; exact hDR
  linarith [hAD', h2, hXAP, hCD', h5, hZCQ, hAP, h8, hCQ, hTX_YZ, hXP_YS, hTR_ZQ,
    dist_comm D R, dist_comm S D]


end Submission
