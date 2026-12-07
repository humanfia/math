import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.ComponentCover

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_characteristic_component_properties

/-- The domain of an inverse attracting Fatou coordinate. -/
def rightHalfPlane (R : ℝ) : Set ℂ := {w | R < w.re}

lemma isOpen_rightHalfPlane (R : ℝ) : IsOpen (rightHalfPlane R) :=
  isOpen_lt continuous_const Complex.continuous_re

lemma convex_rightHalfPlane (R : ℝ) : Convex ℝ (rightHalfPlane R) := by
  exact convex_halfSpace_gt (show IsLinearMap ℝ Complex.re from
    ⟨Complex.add_re, fun t w => by simp⟩) R

lemma rightHalfPlane_nonempty (R : ℝ) : (rightHalfPlane R).Nonempty :=
  ⟨(R + 1 : ℝ), by simp only [rightHalfPlane, mem_setOf_eq, Complex.ofReal_re]; linarith⟩

/-- Lift the Fatou inverse to successively larger half-planes when the return map has no
critical points. Each lift still takes its values in the same bounded component. -/
lemma exists_halfPlane_extensions {F ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ} {a : ℂ}
    (hF : Differentiable ℂ F) (hm : MapsTo F U U)
    (hcov : IsCoveringMap (fun w : U => (⟨F w, hm w.property⟩ : U)))
    (hcrit : ∀ w ∈ U, deriv F w ≠ 0)
    (hψd : DifferentiableOn ℂ ψ (rightHalfPlane R))
    (hψm : MapsTo ψ (rightHalfPlane R) U)
    (hshift : ∀ w ∈ rightHalfPlane R, F (ψ w) = ψ (w + 1))
    (ha : a ∈ rightHalfPlane R) :
    ∀ n : ℕ, ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (rightHalfPlane (R - n)) ∧
      MapsTo L (rightHalfPlane (R - n)) U ∧ EqOn L ψ (rightHalfPlane R) := by
  classical
  letI : ContractibleSpace (rightHalfPlane R) :=
    (convex_rightHalfPlane R).contractibleSpace (rightHalfPlane_nonempty R)
  letI : LocallyPathConnectedSpace (rightHalfPlane R) :=
    (isOpen_rightHalfPlane R).isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  have hplus (x : ℂ) (hx : x ∈ rightHalfPlane R) : x + 1 ∈ rightHalfPlane R := by
    change R < (x + 1).re
    simp only [Complex.add_re, Complex.one_re]
    exact lt_add_of_lt_of_nonneg hx (by norm_num)
  intro n
  induction n with
  | zero => exact ⟨ψ, by simpa using hψd, by simpa using hψm, fun _ _ => rfl⟩
  | succ n ih =>
      obtain ⟨L, hLd, hLm, hLe⟩ := ih
      let V := rightHalfPlane (R - (n + 1 : ℕ))
      have hVo : IsOpen V := isOpen_rightHalfPlane _
      have hsub : rightHalfPlane R ⊆ V := by
        intro w hw
        change R - (n + 1 : ℕ) < w.re
        have hn : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
        change R < w.re at hw
        linarith
      have hVm : MapsTo (fun w : ℂ => w + 1) V (rightHalfPlane (R - n)) := by
        intro w hw
        change R - (n : ℝ) < (w + 1).re
        change R - ((n + 1 : ℕ) : ℝ) < w.re at hw
        simp only [Complex.add_re, Complex.one_re]
        push_cast at hw
        linarith
      letI : ContractibleSpace V :=
        (convex_rightHalfPlane _).contractibleSpace (rightHalfPlane_nonempty _)
      letI : LocallyPathConnectedSpace V := hVo.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
      have hgd : DifferentiableOn ℂ (fun w => L (w + 1)) V :=
        hLd.comp (differentiable_id.add_const (1 : ℂ)).differentiableOn hVm
      let g : C(V, U) := ⟨fun w => ⟨L (w + 1), hLm (hVm w.property)⟩,
        hgd.continuousOn.domRestrict.subtype_mk _⟩
      let aV : V := ⟨a, hsub ha⟩
      let aU : U := ⟨ψ a, hψm ha⟩
      have hbase : (⟨F aU, hm aU.property⟩ : U) = g aV := by
        apply Subtype.ext
        exact (hshift a ha).trans (hLe (hplus a ha)).symm
      obtain ⟨l, ⟨hla, hle⟩, _⟩ := hcov.existsUnique_continuousMap_lifts g aV aU hbase
      let L' : ℂ → ℂ := fun w => if hw : w ∈ V then (l ⟨w, hw⟩ : ℂ) else 0
      have hL' (w : ℂ) (hw : w ∈ V) : L' w = (l ⟨w, hw⟩ : ℂ) := dif_pos hw
      have hL'c : ContinuousOn L' V := by
        rw [continuousOn_iff_continuous_restrict]
        convert continuous_subtype_val.comp l.continuous using 1
        ext w
        exact hL' w w.property
      have hL'm : MapsTo L' V U := by
        intro w hw
        rw [hL' w hw]
        exact (l ⟨w, hw⟩).property
      have hL'eq : ∀ w ∈ V, F (L' w) = L (w + 1) := by
        intro w hw
        rw [hL' w hw]
        exact congrArg Subtype.val (congrFun hle ⟨w, hw⟩)
      refine ⟨L', differentiableOn_lift hVo hL'c hgd hF hL'eq
        (fun w hw => hcrit _ (hL'm hw)), hL'm, ?_⟩
      let j : rightHalfPlane R → V := inclusion hsub
      let k : rightHalfPlane R → U := fun w => ⟨ψ w, hψm w.property⟩
      have hjc : Continuous j := continuous_inclusion hsub
      have hkc : Continuous k := hψd.continuousOn.domRestrict.subtype_mk _
      have heq : (fun w : U => (⟨F w, hm w.property⟩ : U)) ∘ (l ∘ j) =
          (fun w : U => (⟨F w, hm w.property⟩ : U)) ∘ k := by
        funext w
        apply Subtype.ext
        have hh := congrArg Subtype.val (congrFun hle (j w))
        change F (l (j w)) = L ((w : ℂ) + 1) at hh
        exact hh.trans ((hLe (hplus w w.property)).trans (hshift w w.property).symm)
      have hb : (l ∘ j) ⟨a, ha⟩ = k ⟨a, ha⟩ := hla
      have he := hcov.eq_of_comp_eq (l.continuous.comp hjc) hkc heq ⟨a, ha⟩ hb
      intro w hw
      rw [hL' w (hsub hw)]
      exact congrArg Subtype.val (congrFun he ⟨w, hw⟩)

/-- A bounded holomorphic invariant component supporting a Fatou inverse cannot be unramified. -/
lemma no_bounded_cover_with_fatou_inverse {F ψ : ℂ → ℂ} {U : Set ℂ} {R M : ℝ} {a : ℂ}
    (hF : Differentiable ℂ F) (hm : MapsTo F U U)
    (hcov : IsCoveringMap (fun w : U => (⟨F w, hm w.property⟩ : U)))
    (hcrit : ∀ w ∈ U, deriv F w ≠ 0)
    (hb : ∀ w ∈ U, ‖w‖ ≤ M)
    (hψd : DifferentiableOn ℂ ψ (rightHalfPlane R))
    (hψm : MapsTo ψ (rightHalfPlane R) U)
    (hshift : ∀ w ∈ rightHalfPlane R, F (ψ w) = ψ (w + 1))
    (ha : a ∈ rightHalfPlane R) (hda : deriv ψ a ≠ 0) : False := by
  have hdpos : 0 < ‖deriv ψ a‖ := norm_pos_iff.mpr hda
  obtain ⟨n, hn⟩ := exists_nat_gt (max (M / ‖deriv ψ a‖) 0)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnlarge : M < (n : ℝ) * ‖deriv ψ a‖ :=
    (div_lt_iff₀ hdpos).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  obtain ⟨L, hLd, hLm, hLe⟩ := exists_halfPlane_extensions hF hm hcov hcrit hψd hψm hshift ha n
  have hball : closedBall a (n : ℝ) ⊆ rightHalfPlane (R - n) := by
    intro w hw
    change R - (n : ℝ) < w.re
    have hdist : ‖w - a‖ ≤ n := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have hre := Complex.abs_re_le_norm (w - a)
    rw [Complex.sub_re] at hre
    have hlow := (abs_le.mp (hre.trans hdist)).1
    change R < a.re at ha
    linarith
  have hDC : DiffContOnCl ℂ L (ball a (n : ℝ)) :=
    ⟨hLd.mono (ball_subset_closedBall.trans hball),
      hLd.continuousOn.mono (closure_ball_subset_closedBall.trans hball)⟩
  have hbnd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hnpos hDC
    (fun w hw => hb _ (hLm (hball (sphere_subset_closedBall hw))))
  have he : L =ᶠ[𝓝 a] ψ :=
    Filter.mem_of_superset ((isOpen_rightHalfPlane R).mem_nhds ha) hLe
  rw [he.deriv_eq] at hbnd
  have := (le_div_iff₀ hnpos).mp hbnd
  nlinarith

end Submission.Obl.parabolic_characteristic_component_properties
