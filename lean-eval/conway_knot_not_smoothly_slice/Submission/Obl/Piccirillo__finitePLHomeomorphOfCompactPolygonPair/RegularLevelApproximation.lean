import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SubmersionNormals
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmallParameterVariation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.VectorApproximation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RegularPLReplacement

open Set Function Filter Metric LeanEval.KnotTheory Topology
open scoped ContDiff Topology NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- One parameter radius and one open mark neighborhood fit into the
prescribed joint germ at every point of a compact mark. -/
theorem uniform_shift_region {V E : Type*} [NormedAddCommGroup V] [TopologicalSpace E]
    {K : Set E} (ck : IsCompact K) {Z : Set (V × E)}
    (germ : ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:V),x), z ∈ Z) :
    ∃ r > 0, ∃ N : Set E, IsOpen N ∧ K ⊆ N ∧ ball (0:V) r ×ˢ N ⊆ Z := by
  have near : ({0} : Set V) ×ˢ K ⊆ interior Z := by
    rintro ⟨t,x⟩ ⟨rfl,hx⟩
    exact mem_interior_iff_mem_nhds.mpr (germ x hx)
  obtain ⟨J,N,oJ,oN,zJ,kN,sub⟩ := generalized_tube_lemma isCompact_singleton ck isOpen_interior near
  obtain ⟨r,hr,jr⟩ := Metric.mem_nhds_iff.mp (oJ.mem_nhds (zJ (mem_singleton _)))
  exact ⟨r,hr,N,oN,kN,(prod_mono_left jr).trans (sub.trans interior_subset)⟩

/-- Substitute the error of a finite affine approximation into a smooth
coordinate shift. The resulting map is a homeomorphism with small
Lipschitz displacement and with the chosen support. -/
theorem instantiate_coordinate_shift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : R3 →L[ℝ] V) (surj : Surjective L)
    {p : R3 → V} (sp : ContDiff ℝ ∞ p) {P : V × R3 → R3}
    (sP : ContDiff ℝ ∞ P) (p₀ : ∀ x, P (0,x) = x)
    {K N C : Set R3} (ck : IsCompact K) (oN : IsOpen N) (kN : K ⊆ N)
    (cC : IsCompact C) (off : ∀ t x, x ∉ C → P (t,x) = x)
    {ε : ℝ≥0} (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    ∃ (H : R3 ≃ₜ R3) (q : R3 → V) (U : Set R3), IsOpen U ∧ U ⊆ N ∧ K ⊆ U ∧ H ⁻¹' K ⊆ U ∧
      EqOn H id Cᶜ ∧ (∀ x, dist (H x) x ≤ ε) ∧ LipschitzWith ε (fun x => H x-x) ∧
      Continuous q ∧ AffineFormulasOn q univ ∧ (∀ x ∈ U, ‖q x-p x‖ < r) ∧
      ∀ x, H x = P (q x-p x,x) := by
  obtain ⟨R,hR,covered⟩ := (cC.union ck).isBounded.subset_closedBall_lt 0 (0:R3)
  let X := closedBall (0:R3) (R+1)
  have cX : IsCompact X := isCompact_closedBall ..
  have nX : X.Nonempty := ⟨0,mem_closedBall_self (by linarith)⟩
  have inX : C ∪ K ⊆ interior X := by
    intro x hx
    rw [show interior X = ball 0 (R+1) from interior_closedBall' ..]
    exact mem_ball_zero_iff.mpr (lt_add_of_le_of_pos (mem_closedBall_zero_iff.mp (covered hx)) zero_lt_one)
  let U := N ∩ interior X
  have kU : K ⊆ U := subset_inter kN (fun _ hx => inX (Or.inr hx))
  have oU : IsOpen U := oN.inter isOpen_interior
  obtain ⟨w,hw,room⟩ := ck.exists_cthickening_subset_open oU kU
  let η : ℝ≥0 := min ε (min (1/2) ⟨w,hw.le⟩)
  have hη : 0 < η := lt_min hε (lt_min (by norm_num) hw)
  have ηε : η ≤ ε := min_le_left ..
  have η₁ : η ≤ 1/2 := (min_le_right ..).trans (min_le_left ..)
  have ηw : (η:ℝ) ≤ w := (min_le_right ..).trans (min_le_right ..)
  let D (z : V × R3) := P z-z.2
  have sD : ContDiff ℝ ∞ D := sP.sub contDiff_snd
  obtain ⟨a,ha,stable⟩ := small_parameter_variation sD (fun x => by simp [D,p₀])
    cX (convex_closedBall ..) hη
  let δ : ℝ≥0 := min a ⟨r/2,(half_pos hr).le⟩
  have hδ : 0 < δ := lt_min ha (half_pos hr)
  obtain ⟨q,cq,fq,err,lerr⟩ := approximate_regular_target L surj cX nX
    (convex_closedBall ..) sp hδ
  let e (x : R3) := q x-p x
  let v (x : R3) := D (e x,x)
  obtain ⟨bound,lX⟩ := stable e (fun x hx => (err x hx).trans (min_le_left ..))
    (lerr.weaken (min_le_left ..))
  have out (x : R3) (hx : x ∉ C) : v x = 0 := sub_eq_zero.mpr (off _ _ hx)
  have levery : LipschitzWith η v := lipschitz_zero_extension cX lX
    (fun x hx => out x (fun hc => hx (inX (Or.inl hc))))
  obtain ⟨H,hH⟩ := Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.homeomorph_of_displacement
    v (levery.weaken η₁)
  have disp (x : R3) : H x-x = v x := by rw [hH,add_sub_cancel_left]
  have distH (x : R3) : dist (H x) x ≤ η := by
    rw [dist_eq_norm,disp]
    by_cases hc : x ∈ C
    · exact bound x (interior_subset (inX (Or.inl hc)))
    · rw [out x hc,norm_zero]; exact η.coe_nonneg
  have matchH (x : R3) : H x = P (e x,x) := by rw [hH]; change x+(P (e x,x)-x) = _; abel
  refine ⟨H,q,U,oU,inter_subset_left,kU,fun x hx => room (mem_cthickening_of_dist_le x (H x) w K hx ?_),
    fun x hx => by rw [hH,out _ hx,add_zero,id_eq],fun x => (distH x).trans ηε,?_,cq,fq,?_,matchH⟩
  · exact (dist_comm x (H x) ▸ distH x).trans ηw
  · simpa only [disp] using levery.weaken ηε
  · intro x hx
    exact (show ‖e x‖ ≤ (δ:ℝ) from err x (interior_subset hx.2)).trans_lt
      ((show (δ:ℝ) ≤ r/2 from min_le_right ..).trans_lt (half_lt_self hr))

/-- Near a compact regular set, a smooth list of defining equations is
simultaneously piecewise affine after an ambient change of variables in W.
The position and Lipschitz constant of the displacement can be arbitrarily
small. The valid open region contains both the initial and recovered mark. -/
theorem approximate_regular_coordinates {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] {p : R3 → V} (sp : ContDiff ℝ ∞ p)
    {K W : Set R3} (ck : IsCompact K) (nk : K.Nonempty) (ow : IsOpen W) (kw : K ⊆ W)
    (reg : ∀ x ∈ K, Surjective (fderiv ℝ p x)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (H : R3 ≃ₜ R3) (q : R3 → V) (U C : Set R3), IsOpen U ∧ K ⊆ U ∧ H ⁻¹' K ⊆ U ∧
      IsCompact C ∧ C ⊆ W ∧ EqOn H id Cᶜ ∧ (∀ x, dist (H x) x ≤ ε) ∧
      LipschitzWith ε (fun x => H x-x) ∧ Continuous q ∧ AffineFormulasOn q univ ∧
      EqOn (p ∘ H) q U := by
  obtain ⟨P,sP,p₀,⟨C,cC,cw,off⟩,shift⟩ := shift_of_surjective_derivative sp ck ow kw reg
  let Z := {z : V × R3 | p (P z) = p z.2+z.1}
  obtain ⟨r,hr,N,oN,kN,sub⟩ := uniform_shift_region (Z := Z) ck shift
  obtain ⟨x₀,h₀⟩ := nk
  obtain ⟨H,q,U,oU,uN,kU,inv,fixH,distH,lip,cq,fq,err,eq⟩ := instantiate_coordinate_shift
    (fderiv ℝ p x₀) (reg _ h₀) sp sP p₀ ck oN kN cC off hε hr
  refine ⟨H,q,U,C,oU,kU,inv,cC,cw,fixH,distH,lip,cq,fq,fun x hx => ?_⟩
  have valid := sub (a := (q x-p x,x)) ⟨mem_ball_zero_iff.mpr (err x hx),uN hx⟩
  change p (H x) = q x
  rw [eq]
  exact valid.trans (by change p x+(q x-p x) = q x; abel)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
