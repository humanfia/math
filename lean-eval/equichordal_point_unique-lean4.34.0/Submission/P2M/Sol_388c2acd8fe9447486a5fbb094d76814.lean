import Submission.P2M.Context_6f05a0bac35e467595307c6de0457127
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_predecessor_homeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_reversible_history_pair_homeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_central_reversal
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_real_boundary_lift
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_frontier_vertical_and_central_symmetry
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Mathlib.Tactic
                                                                                     
                                                                           
                                                                              
                                                                                 
                                                                                          
                                                                            
                     

open Geometry.Equichordal LeanEval.Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_388c2acd8fe9447486a5fbb094d76814.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ J : CP2 ≃ₜ CP2,
      Function.Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
      let H := {xy : W × W // T.phase xy.1 = J (T.phase xy.2)}
      Nonempty H ∧ T2Space H ∧ SecondCountableTopology H ∧ LocallyCompactSpace H ∧
      ∃ S : H ≃ₜ H,
        (∀ x, (S x).val.1 = T.shift x.val.1 ∧ T.shift (S x).val.2 = x.val.2) ∧
        (∀ x, T.shift (S.symm x).val.1 = x.val.1 ∧ (S.symm x).val.2 = T.shift x.val.2) ∧
        (∀ (n : ℤ) (x : H),
          T.parameter ((S ^ n) x).val.1 = (D.B.μ : ℂ) ^ n * T.parameter x.val.1 ∧
          T.parameter ((S ^ n) x).val.2 = (D.B.μ : ℂ) ^ (-n) * T.parameter x.val.2) ∧
        (∀ (n : ℤ) (x : H),
          T.parameter ((S ^ n) x).val.1 * T.parameter ((S ^ n) x).val.2 =
            T.parameter x.val.1 * T.parameter x.val.2) ∧
        (∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
          (T.phase x.val.1) (T.phase (S x).val.1)) ∧
        ∀ F : H → H,
          (∀ x, (F x).val.1 = T.shift x.val.1 ∧ T.shift (F x).val.2 = x.val.2) → F = S := by
  classical
  obtain ⟨J, hJi, hJa, hJr⟩ := cartesian_projective_central_reversal
  refine ⟨J, hJi, hJa, hJr, ?_⟩
  dsimp only
  let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let H := {xy : W × W // T.phase xy.1 = J (T.phase xy.2)}
  letI : T2Space W := T.hausdorff
  letI : SecondCountableTopology W := T.secondCountable
  letI : LocallyCompactSpace W := T.locallyCompact
  letI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  have hclosed : IsClosed {xy : W × W | T.phase xy.1 = J (T.phase xy.2)} :=
    isClosed_eq (T.phase_continuous.comp continuous_fst)
      (J.continuous.comp (T.phase_continuous.comp continuous_snd))
  have hne : Nonempty H := by
    obtain ⟨B, L, hBe, _, hBr, hB0, _, _, _, hLp, _⟩ :=
      rawBoundaryTrajectory_real_boundary_lift cfg D T
    have haxis : -(axisPoint (1 / 2)) = axisPoint (-1 / 2) := by
      ext i
      fin_cases i <;> norm_num [axisPoint]
    have hB1 : (B 1 : Plane) ≠ axisPoint (-1 / 2) := by
      intro hh
      have heq : B 1 = B 0 := Subtype.ext (hh.trans hB0.symm)
      have := hBe.injective heq
      norm_num at this
    have hn : -(B 1 : Plane) ∈ frontier cfg.K := by
      have hh : -(B 1 : Plane) ∈ (fun p : Plane => -p) '' frontier cfg.K :=
        ⟨B 1, (B 1).property, rfl⟩
      simpa only [(normalized_frontier_vertical_and_central_symmetry cfg).2] using hh
    let q : frontier cfg.K := ⟨-(B 1 : Plane), hn⟩
    have hq : (q : Plane) ≠ axisPoint (1 / 2) := by
      intro hh
      apply hB1
      have hx := congrArg Neg.neg hh
      simpa only [q, neg_neg, haxis] using hx
    obtain ⟨t, ht⟩ : q ∈ range B := hBr.symm ▸ hq
    refine ⟨⟨(L 1, L t), ?_⟩⟩
    change T.phase (L 1) = J (T.phase (L t))
    rw [hLp, hLp, hJa, ht]
    have hp : -complexifyPoint (q : Plane) = complexifyPoint (B 1) := by
      simp [q, complexifyPoint]
    rw [hp]
  obtain ⟨e, he, _, _⟩ := rawBoundaryTrajectory_predecessor_homeomorph cfg D T
  obtain ⟨S, hS, hSi, _, hSu⟩ := reversible_history_pair_homeomorph
    (CartesianProjectiveRelation (cfg.b : ℂ)) T.shift T.phase T.shift_proper.continuous
    T.phase_continuous e he J hJi (hJr cfg.b)
  have hm : (D.B.μ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt D.B.μ_mem.1
  have hs : ∀ x : H, T.parameter (S x).val.1 = (D.B.μ : ℂ) * T.parameter x.val.1 := by
    intro x
    rw [(hS x).1, T.parameter_shift]
  have hu : ∀ x : H, T.parameter (S x).val.2 = (D.B.μ : ℂ)⁻¹ * T.parameter x.val.2 := by
    intro x
    apply (eq_inv_mul_iff_mul_eq₀ hm).mpr
    rw [← T.parameter_shift, (hS x).2]
  have hpowers : ∀ (g : H ≃ₜ H) (a : ℂ) (p : H → ℂ), a ≠ 0 →
      (∀ x, p (g x) = a * p x) → ∀ (n : ℤ) x, p ((g ^ n) x) = a ^ n * p x := by
    intro g a p ha hscale
    have hi : ∀ x, p (g.symm x) = a⁻¹ * p x := by
      intro x
      apply (eq_inv_mul_iff_mul_eq₀ ha).mpr
      rw [← hscale, g.apply_symm_apply]
    have hn : ∀ (f : H ≃ₜ H) (c : ℂ), (∀ x, p (f x) = c * p x) →
        ∀ (n : ℕ) x, p ((f ^ n) x) = c ^ n * p x := by
      intro f c hf n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', Homeomorph.mul_apply, hf, ih, pow_succ', mul_assoc]
    intro n x
    cases n with
    | ofNat n =>
      change p ((g ^ (n : ℤ)) x) = a ^ (n : ℤ) * p x
      simpa only [zpow_natCast] using hn g a hscale n x
    | negSucc n =>
      simpa only [zpow_negSucc, inv_pow] using hn g⁻¹ a⁻¹ hi (n + 1) x
  have hz : ∀ (n : ℤ) (x : H),
      T.parameter ((S ^ n) x).val.1 = (D.B.μ : ℂ)^n * T.parameter x.val.1 ∧
      T.parameter ((S ^ n) x).val.2 = (D.B.μ : ℂ)^(-n) * T.parameter x.val.2 := by
    intro n x
    refine ⟨hpowers S _ (fun x => T.parameter x.val.1) hm hs n x, ?_⟩
    simpa only [inv_zpow, zpow_neg] using
      hpowers S _ (fun x => T.parameter x.val.2) (inv_ne_zero hm) hu n x
  haveI : SecondCountableTopology (W × W) := inferInstance
  haveI : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  refine ⟨hne, inferInstance, inferInstance, hclosed.locallyCompactSpace, S, hS, hSi, hz, ?_, ?_, hSu⟩
  · intro n x
    rw [(hz n x).1, (hz n x).2, zpow_neg]
    calc
      _ = ((D.B.μ : ℂ)^n * ((D.B.μ : ℂ)^n)⁻¹) *
          (T.parameter x.val.1 * T.parameter x.val.2) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (zpow_ne_zero n hm), one_mul]
  · intro x
    rw [(hS x).1]
    exact T.phase_relation x.val.1

