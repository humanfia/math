import Submission.P2M.Context_c54b6cbe7a014396b8efd206cdc439ee
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_two_sided_shift
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_parameter_tube_fan_cover
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_projective_history_product_lower_bound
import Submission.Theorems.Thm_Geometry_Equichordal_reciprocal_action_product_estimates
import Submission.Theorems.Thm_Geometry_Equichordal_reciprocal_action_quotient_covering
import Mathlib.Tactic
                                                                              
                                                                                       
                                                                                               
                                                                            
                                                                            
                     

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_1317a8f4cd044be88c9c2648c2e95596.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ J : CP2 ≃ₜ CP2,
      Function.Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
      let H := {xy : W × W // T.phase xy.1 = J (T.phase xy.2)}
      Nonempty H ∧ T2Space H ∧ SecondCountableTopology H ∧ LocallyCompactSpace H ∧
      ∃ act : AddAction ℤ H,
        letI : AddAction ℤ H := act
        ContinuousConstVAdd ℤ H ∧
        (∀ x : H,
          ((1 : ℤ) +ᵥ x : H).val.1 = T.shift x.val.1 ∧
          T.shift ((1 : ℤ) +ᵥ x : H).val.2 = x.val.2) ∧
        (∀ x : H,
          T.shift ((-1 : ℤ) +ᵥ x : H).val.1 = x.val.1 ∧
          ((-1 : ℤ) +ᵥ x : H).val.2 = T.shift x.val.2) ∧
        (∀ (n : ℤ) (x : H),
          T.parameter (n +ᵥ x : H).val.1 = (D.B.μ : ℂ)^n * T.parameter x.val.1 ∧
          T.parameter (n +ᵥ x : H).val.2 = (D.B.μ : ℂ)^(-n) * T.parameter x.val.2) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < D.r ∧
          (∀ x : H, δ ≤ max ‖T.parameter x.val.1‖ ‖T.parameter x.val.2‖) ∧
          (∀ x : H,
            T.parameter x.val.1 ≠ 0 ∧ T.parameter x.val.2 ≠ 0 ∧
            D.B.μ * δ^2 ≤ ‖T.parameter x.val.1 * T.parameter x.val.2‖ ∧
            ‖(T.parameter x.val.1 * T.parameter x.val.2)⁻¹‖ ≤ (D.B.μ * δ^2)⁻¹) ∧
          let Q := AddAction.orbitRel.Quotient ℤ H
          let π : H → Q := Quotient.mk (AddAction.orbitRel ℤ H)
          IsAddQuotientCoveringMap π ℤ ∧ T2Space Q ∧ SecondCountableTopology Q ∧
          ∃! g : Q → ℂ,
            Continuous g ∧
            (∀ x : H, g (π x) = (T.parameter x.val.1 * T.parameter x.val.2)⁻¹) ∧
            ∀ q : Q, g q ≠ 0 ∧ ‖g q‖ ≤ (D.B.μ * δ^2)⁻¹ := by
  classical
  obtain ⟨J, hJi, hJa, hJr, hne, hT2, hcount, hlc, S, hS, hSi, hz, _, _, _⟩ :=
    rawBoundaryTrajectory_two_sided_shift cfg D T
  refine ⟨J, hJi, hJa, hJr, hne, hT2, hcount, hlc, ?_⟩
  let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let H := {xy : W × W // T.phase xy.1 = J (T.phase xy.2)}
  letI : T2Space H := hT2
  letI : SecondCountableTopology H := hcount
  letI : LocallyCompactSpace H := hlc
  let act : AddAction ℤ H := {
    vadd := fun n x => (S ^ n) x
    zero_vadd := fun x => by change (S ^ (0 : ℤ)) x = x; simp
    add_vadd := fun m n x => by
      change (S ^ (m + n)) x = (S ^ m) ((S ^ n) x)
      rw [zpow_add, Homeomorph.mul_apply] }
  refine ⟨act, ?_⟩
  letI : AddAction ℤ H := act
  have hact (n : ℤ) (x : H) : (n +ᵥ x : H) = (S ^ n) x := rfl
  haveI : ContinuousConstVAdd ℤ H := ⟨fun n => (S ^ n).continuous⟩
  have hforward : ∀ x : H,
      ((1 : ℤ) +ᵥ x : H).val.1 = T.shift x.val.1 ∧
      T.shift ((1 : ℤ) +ᵥ x : H).val.2 = x.val.2 := by
    intro x
    simpa only [hact, zpow_one] using hS x
  have hbackward : ∀ x : H,
      T.shift ((-1 : ℤ) +ᵥ x : H).val.1 = x.val.1 ∧
      ((-1 : ℤ) +ᵥ x : H).val.2 = T.shift x.val.2 := by
    intro x
    simpa only [hact, zpow_neg_one, Homeomorph.inv_apply] using hSi x
  refine ⟨inferInstance, hforward, hbackward, hz, ?_⟩
  let s : H → ℂ := fun x => T.parameter x.val.1
  let u : H → ℂ := fun x => T.parameter x.val.2
  have hsc : Continuous s := T.parameter_continuous.comp (continuous_fst.comp continuous_subtype_val)
  have huc : Continuous u := T.parameter_continuous.comp (continuous_snd.comp continuous_subtype_val)
  have hs : ∀ x, s ((1 : ℤ) +ᵥ x) = (D.B.μ : ℂ) * s x := by
    intro x
    simpa only [s, hact, zpow_one] using (hz 1 x).1
  have hu : ∀ x, u ((1 : ℤ) +ᵥ x) = (D.B.μ : ℂ)⁻¹ * u x := by
    intro x
    simpa only [u, hact, zpow_one, zpow_neg_one] using (hz 1 x).2
  obtain ⟨r, hr, _, hrD, hbound⟩ :=
    boundaryFanData_projective_history_product_lower_bound cfg D D.r D.r_pos
  let δ : ℝ := D.B.μ * r
  have hδ : 0 < δ := mul_pos D.B.μ_mem.1 hr
  have hδr : δ < r := mul_lt_of_lt_one_left hr D.B.μ_mem.2
  have hδsq : δ^2 < D.B.μ * r^2 := by
    change (D.B.μ * r)^2 < D.B.μ * r^2
    rw [mul_pow]
    apply mul_lt_mul_of_pos_right _ (sq_pos_of_pos hr)
    nlinarith [mul_pos D.B.μ_mem.1 (sub_pos.mpr D.B.μ_mem.2)]
  have hsep : ∀ x : H, δ ≤ max ‖s x‖ ‖u x‖ := by
    intro x
    by_contra! hlt
    obtain ⟨ha, hb⟩ := max_lt_iff.mp hlt
    obtain ⟨v, hv⟩ := rawBoundaryTrajectory_parameter_tube_fan_cover cfg D T x.val.1
      ((ha.trans hδr).trans hrD)
    obtain ⟨w, hw⟩ := rawBoundaryTrajectory_parameter_tube_fan_cover cfg D T x.val.2
      ((hb.trans hδr).trans hrD)
    let H0 : CartesianProjectiveHistory (cfg.b : ℂ) 0 :=
      ⟨fun _ => T.phase x.val.1, fun i => Fin.elim0 i⟩
    have hfirst : H0.val 0 = affineToCP2 (-semiProjectivePoint (cfg.b : ℂ)
        (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w (u x)).1
        (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w (u x)).2) := by
      change T.phase x.val.1 = _
      rw [x.property, hw, hJa]
    have hlast : H0.val (Fin.last 0) = affineToCP2 (semiProjectivePoint (cfg.b : ℂ)
        (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) v (s x)).1
        (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) v (s x)).2) := hv
    have hh := hbound 0 w v (u x) (s x) H0 (hb.trans hδr) (ha.trans hδr) hfirst hlast
    simp only [pow_zero, div_one, norm_mul] at hh
    have hle : ‖u x‖ * ‖s x‖ ≤ δ^2 := by
      simpa only [pow_two] using mul_le_mul hb.le ha.le (norm_nonneg _) hδ.le
    linarith
  have hdata := reciprocal_action_product_estimates s u D.B.μ δ
    D.B.μ_mem.1 D.B.μ_mem.2 hδ hs hu hsep
  refine ⟨δ, hδ, hδr.trans hrD, hsep, ?_, ?_⟩
  · intro x
    exact ⟨(hdata x).1, (hdata x).2.1, (hdata x).2.2.1, (hdata x).2.2.2.1⟩
  let Q := AddAction.orbitRel.Quotient ℤ H
  let π : H → Q := Quotient.mk (AddAction.orbitRel ℤ H)
  obtain ⟨hπ, hQT2⟩ := reciprocal_action_quotient_covering s u hsc D.B.μ δ
    D.B.μ_mem.1 D.B.μ_mem.2 hδ hs hu hsep
  have hQcount : SecondCountableTopology Q :=
    hπ.toIsQuotientMap.secondCountableTopology hπ.isCoveringMap.isOpenMap
  let F : H → ℂ := fun x => (s x * u x)⁻¹
  have hFc : Continuous F := (hsc.mul huc).inv₀
    (fun x => mul_ne_zero (hdata x).1 (hdata x).2.1)
  have hFr : ∀ x y, (AddAction.orbitRel ℤ H).r x y → F x = F y := by
    intro x y h
    obtain ⟨n, hn⟩ := AddAction.mem_orbit_iff.mp h
    rw [← hn]
    exact congrArg Inv.inv ((hdata y).2.2.2.2 n)
  let g : Q → ℂ := Quotient.lift F hFr
  have hgc : Continuous g := hFc.quotient_lift hFr
  have hgf : ∀ x : H, g (π x) = (s x * u x)⁻¹ := fun _ => rfl
  refine ⟨hπ, hQT2, hQcount, g, ⟨hgc, hgf, ?_⟩, ?_⟩
  · intro q
    obtain ⟨x, rfl⟩ := hπ.surjective q
    rw [hgf]
    exact ⟨inv_ne_zero (mul_ne_zero (hdata x).1 (hdata x).2.1), (hdata x).2.2.2.1⟩
  · intro g' hg'
    funext q
    obtain ⟨x, rfl⟩ := hπ.surjective q
    exact (hg'.2.1 x).trans (hgf x).symm

