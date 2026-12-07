import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.ClassificationOfSurfaces.Moise.NoRetraction

namespace Submission.Obl.parabolic_boundary_conjugacy_germs

open Set Function Filter Topology Metric
open scoped unitInterval

noncomputable def radial (z : ℂ) : Circle := Circle.exp z.arg

lemma radial_coe {z : ℂ} (hz : z ≠ 0) : (radial z : ℂ) = z / (‖z‖ : ℂ) := by
  apply (eq_div_iff (by simpa using hz : (‖z‖ : ℂ) ≠ 0)).mpr
  simpa only [radial, Circle.coe_exp, mul_comm] using Complex.norm_mul_exp_arg_mul_I z

lemma radial_circle (z : Circle) : radial z = z := Circle.exp_arg z

lemma radial_pos_mul (r : ℝ) (hr : 0 < r) (z : Circle) : radial ((r : ℂ) * z) = z := by
  apply Circle.coe_injective
  rw [radial_coe (mul_ne_zero (by exact_mod_cast hr.ne') z.coe_ne_zero)]
  simp [abs_of_pos hr, hr.ne']

lemma continuousOn_radial : ContinuousOn radial ({0}ᶜ : Set ℂ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_induced_rng.mpr
  change Continuous (fun z : ({0}ᶜ : Set ℂ) => (radial z : ℂ))
  have heq : (fun z : ({0}ᶜ : Set ℂ) => (radial z : ℂ)) =
      (fun z : ({0}ᶜ : Set ℂ) => (z : ℂ) / (‖(z : ℂ)‖ : ℂ)) := by
    funext z
    exact radial_coe z.property
  rw [heq]
  exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property))

lemma continuous_radial_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) : Continuous (fun x => radial (f x)) :=
  continuousOn_radial.comp_continuous hf (fun x => h0 x)

/-- A path in the complement of a closed set supplies a continuous argument of the
ratio of the directions from its two endpoints. -/
lemma exists_argument_ratio {S : Set ℂ} (hS : IsClosed S) {a b : ℂ}
    (hab : JoinedIn Sᶜ b a) :
    ∃ L : C(ℂ, ℝ), ∀ z ∈ S,
      Circle.exp (L z) = radial (z - a) / radial (z - b) := by
  obtain ⟨γ, hγ⟩ := hab
  have hb : b ∉ S := by simpa using hγ 0
  have hnum : Continuous (fun p : I × S => radial ((p.2 : ℂ) - γ p.1)) := by
    apply continuous_radial_comp
    · exact (continuous_subtype_val.comp continuous_snd).sub
        (γ.continuous.comp continuous_fst)
    · intro p h
      exact hγ p.1 (sub_eq_zero.mp h ▸ p.2.property)
  have hden : Continuous (fun p : I × S => radial ((p.2 : ℂ) - b)) := by
    apply continuous_radial_comp
    · exact (continuous_subtype_val.comp continuous_snd).sub continuous_const
    · intro p h
      exact hb (sub_eq_zero.mp h ▸ p.2.property)
  let H : C(I × S, Circle) :=
    ⟨fun p => radial ((p.2 : ℂ) - γ p.1) / radial ((p.2 : ℂ) - b),
      hnum.mul (continuous_inv.comp hden)⟩
  have hH0 : ∀ z : S, H (0, z) = Circle.exp ((ContinuousMap.const S (0 : ℝ)) z) := by
    intro z
    change radial ((z : ℂ) - γ 0) / radial ((z : ℂ) - b) = Circle.exp 0
    simp
  let H' := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const S (0 : ℝ)) hH0
  let l : C(S, ℝ) := ⟨fun z => H' (1, z), H'.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨L, hL⟩ := l.exists_restrict_eq hS
  refine ⟨L, ?_⟩
  intro z hz
  have h := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H
    (ContinuousMap.const S (0 : ℝ)) hH0) (1, (⟨z, hz⟩ : S))
  have hLz : L z = l ⟨z, hz⟩ := congrArg (fun f : C(S, ℝ) => f ⟨z, hz⟩) hL
  rw [hLz]
  change Circle.exp (l ⟨z, hz⟩) = radial (z - γ 1) / radial (z - b) at h
  simpa only [Path.target] using h

/-- Continuous arguments glue across a connected overlap, after adding a constant
multiple of a full turn to one of them. -/
lemma glue_arguments {S T : Set ℂ} (hS : IsClosed S) (hT : IsClosed T)
    (hST : IsPreconnected (S ∩ T)) {q : ℂ → Circle}
    (L₁ L₂ : C(ℂ, ℝ)) (h₁ : ∀ z ∈ S, Circle.exp (L₁ z) = q z)
    (h₂ : ∀ z ∈ T, Circle.exp (L₂ z) = q z) :
    ∃ L : C(ℂ, ℝ), ∀ z ∈ S ∪ T, Circle.exp (L z) = q z := by
  classical
  obtain ⟨d, hd, hdeq⟩ : ∃ d : ℝ, Circle.exp d = 1 ∧
      ∀ z ∈ S ∩ T, L₁ z = L₂ z + d := by
    by_cases hne : (S ∩ T).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      have hphase : ∀ z ∈ S ∩ T, Circle.exp (L₁ z - L₂ z) = 1 := by
        intro z hz
        rw [Circle.exp_sub, h₁ z hz.1, h₂ z hz.2]
        simp
      refine ⟨L₁ z₀ - L₂ z₀, hphase z₀ hz₀, ?_⟩
      have hc := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hST
        (L₁.continuous.sub L₂.continuous).continuousOn continuous_const.continuousOn
        (show EqOn (Circle.exp ∘ (fun z => L₁ z - L₂ z))
          (Circle.exp ∘ (fun _ => L₁ z₀ - L₂ z₀)) (S ∩ T) from by
          intro z hz
          dsimp only [Function.comp_def]
          rw [hphase z hz, hphase z₀ hz₀]) hz₀ rfl
      intro z hz
      have h := hc hz
      change L₁ z - L₂ z = L₁ z₀ - L₂ z₀ at h
      linarith
    · exact ⟨0, Circle.exp_zero, fun z hz => (hne ⟨z, hz⟩).elim⟩
  let f : ℂ → ℝ := S.piecewise L₁ (fun z => L₂ z + d)
  have hfS : ∀ z ∈ S, f z = L₁ z := fun z hz => Set.piecewise_eq_of_mem S _ _ hz
  have hfT : ∀ z ∈ T, f z = L₂ z + d := by
    intro z hz
    by_cases hzS : z ∈ S
    · exact (hfS z hzS).trans (hdeq z ⟨hzS, hz⟩)
    · exact Set.piecewise_eq_of_notMem S _ _ hzS
  have hf : ContinuousOn f (S ∪ T) :=
    (L₁.continuous.continuousOn.congr hfS).union_of_isClosed
      ((L₂.continuous.add continuous_const).continuousOn.congr hfT) hS hT
  let l : C(↥(S ∪ T), ℝ) := ⟨_, hf.domRestrict⟩
  obtain ⟨L, hL⟩ := l.exists_restrict_eq (hS.union hT)
  refine ⟨L, ?_⟩
  intro z hz
  have hLz : L z = f z := congrArg (fun k : C(↥(S ∪ T), ℝ) => k ⟨z, hz⟩) hL
  rw [hLz]
  rcases hz with hz | hz
  · rw [hfS z hz, h₁ z hz]
  · rw [hfT z hz, Circle.exp_add, h₂ z hz, hd, mul_one]

lemma no_global_radial_extension (a : ℂ) {R : ℝ} (hR : 0 < R)
    (H : C(ℂ, Circle)) (hH : ∀ z : ℂ, R ≤ dist z a → H z = radial (z - a)) : False := by
  apply LeanEval.Topology.ClassificationOfSurfaces.Moise.no_retraction_closedUnitDisk
  let r : LeanEval.Topology.ClassificationOfSurfaces.Moise.ClosedUnitDisk → Circle :=
    fun z => H (a + (R : ℂ) * (z : ℂ))
  refine ⟨r, ?_, ?_⟩
  · exact H.continuous.comp (continuous_const.add
      (continuous_const.mul continuous_subtype_val))
  · intro z
    change H (a + (R : ℂ) * (z : ℂ)) = z
    rw [hH _ (by simp [dist_eq_norm, abs_of_pos hR])]
    simpa only [add_sub_cancel_left] using radial_pos_mul R hR z

/-- If a bounded open set contains one endpoint and its closure misses the other,
the ratio of their directions has no continuous argument on its boundary. -/
lemma argument_ratio_obstruction {D : Set ℂ} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℂ} (ha : a ∈ D) (hb : b ∉ closure D)
    (L : C(ℂ, ℝ))
    (hL : ∀ z ∈ frontier D, Circle.exp (L z) = radial (z - a) / radial (z - b)) : False := by
  classical
  let f : ℂ → Circle := fun z => Circle.exp (L z) * radial (z - b)
  let g : ℂ → Circle := fun z => radial (z - a)
  have hf : ContinuousOn f (closure D) := by
    refine (Circle.exp.continuous.comp L.continuous).continuousOn.mul
      (continuousOn_radial.comp (continuous_id.sub continuous_const).continuousOn ?_)
    intro z hz h0
    exact hb (sub_eq_zero.mp h0 ▸ hz)
  have hg : ContinuousOn g (closure Dᶜ) := by
    refine continuousOn_radial.comp (continuous_id.sub continuous_const).continuousOn ?_
    intro z hz h0
    have haz : a ∈ closure Dᶜ := sub_eq_zero.mp h0 ▸ hz
    rw [closure_compl, hD.interior_eq] at haz
    exact haz ha
  have hfg : ∀ z ∈ frontier D, f z = g z := by
    intro z hz
    change Circle.exp (L z) * radial (z - b) = radial (z - a)
    rw [hL z hz]
    simp
  let H : C(ℂ, Circle) := ⟨D.piecewise f g, continuous_piecewise hfg hf hg⟩
  obtain ⟨R, hR⟩ := hDb.subset_ball a
  have hR0 : 0 < R := by simpa only [mem_ball, dist_self] using hR ha
  apply no_global_radial_extension a hR0 H
  intro z hz
  have hzD : z ∉ D := fun h => not_lt_of_ge hz (hR h)
  exact Set.piecewise_eq_of_notMem D f g hzD

lemma no_separation_of_connected_overlap {S T D : Set ℂ}
    (hS : IsClosed S) (hT : IsClosed T) (hST : IsPreconnected (S ∩ T))
    {a b : ℂ} (hSpath : JoinedIn Sᶜ b a) (hTpath : JoinedIn Tᶜ b a)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (ha : a ∈ D)
    (hb : b ∉ closure D) (hfront : frontier D ⊆ S ∪ T) : False := by
  obtain ⟨L₁, h₁⟩ := exists_argument_ratio hS hSpath
  obtain ⟨L₂, h₂⟩ := exists_argument_ratio hT hTpath
  obtain ⟨L, hL⟩ := glue_arguments hS hT hST L₁ L₂ h₁ h₂
  exact argument_ratio_obstruction hD hDb ha hb L (fun z hz => hL z (hfront hz))

lemma closure_component_inter_subset {O : Set ℂ} (hO : IsOpen O) (a : ℂ) :
    closure (connectedComponentIn O a) ∩ O ⊆ connectedComponentIn O a := by
  rintro z ⟨hz, hzO⟩
  have hzC : z ∈ connectedComponentIn O z := mem_connectedComponentIn hzO
  obtain ⟨t, ht, htC⟩ := mem_closure_iff_nhds.mp hz _
    (hO.connectedComponentIn.mem_nhds hzC)
  have ht1 := connectedComponentIn_eq ht
  have ht2 := connectedComponentIn_eq htC
  rw [ht1, ← ht2] at hzC
  exact hzC

lemma frontier_component_subset {O : Set ℂ} (hO : IsOpen O) (a : ℂ) :
    frontier (connectedComponentIn O a) ⊆ Oᶜ := by
  intro z hz hzO
  apply hz.2
  rw [hO.connectedComponentIn.interior_eq]
  exact closure_component_inter_subset hO a ⟨hz.1, hzO⟩

end Submission.Obl.parabolic_boundary_conjugacy_germs
