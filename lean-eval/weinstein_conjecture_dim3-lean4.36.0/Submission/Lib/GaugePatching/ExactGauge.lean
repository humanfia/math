import Submission.Lib.ReebFlow.Contact
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Set Filter Bundle Function VectorField
open scoped Manifold ContDiff Topology
namespace Submission.Lib.GaugePatching
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The differential of a smooth real function as a smooth covector section. -/
noncomputable def gaugeDifferential {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    OneForm I (M := M) := by
  refine ⟨mfderiv I 𝓘(ℝ) f, fun x ↦ (Bundle.contMDiffAt_section_iff x).mpr ?_⟩
  apply ((hf x).mfderiv_const (m := ∞) (by simp)).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  ext v
  change (trivializationAt ℝ (Trivial M ℝ) x).continuousLinearMapAt ℝ y
      (mfderiv I 𝓘(ℝ) f y ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)) =
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (f x)).continuousLinearMapAt ℝ (f y)
      (mfderiv I 𝓘(ℝ) f y ((trivializationAt E (TangentSpace I) x).symmL ℝ y v))
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by simp),
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by simp)]
  simp [mfld_simps]

omit [IsManifold I ∞ M] in
private theorem vectorField_action_in_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : V → M} {p : V} (he : MDifferentiableAt 𝓘(ℝ,V) I e p)
    (hi : (mfderiv 𝓘(ℝ,V) I e p).IsInvertible) {G : M → ℝ}
    (hG : MDifferentiableAt I 𝓘(ℝ) G (e p)) (X : (x : M) → TangentSpace I x) :
    fderiv ℝ (G ∘ e) p (mpullback 𝓘(ℝ,V) I e X p) = mfderiv I 𝓘(ℝ) G (e p) (X (e p)) := by
  have hd := mfderiv_comp p hG he
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (G ∘ e) p = _ at hd
  rw [hd]
  change mfderiv I 𝓘(ℝ) G (e p) (mfderiv 𝓘(ℝ,V) I e p ((mfderiv 𝓘(ℝ,V) I e p).inverse (X (e p)))) = _
  exact congrArg (mfderiv I 𝓘(ℝ) G (e p)) ((hi.inverse_apply_eq.mp rfl).symm)

set_option backward.isDefEq.respectTransparency false in
theorem gaugeDifferential_commutator [FiniteDimensional ℝ E] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X Y : SmoothVectorField I (M := M)) (x : M) :
    (mfderiv I 𝓘(ℝ) f x (mlieBracket I (⇑X) (⇑Y) x) : ℝ) =
      @Sub.sub ℝ _ (mfderiv I 𝓘(ℝ) (fun q ↦ (gaugeDifferential hf q) (Y q)) x (X x))
        (mfderiv I 𝓘(ℝ) (fun q ↦ (gaugeDifferential hf q) (X q)) x (Y x)) := by
  have := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  let e := extChartAt I x
  let p := e x
  let g := f ∘ e.symm
  let V (X : SmoothVectorField I (M := M)) := mpullback 𝓘(ℝ,E) I e.symm (⇑X)
  have hp : p ∈ e.target := mem_extChartAt_target _
  have he {z : E} (hz : z ∈ e.target) : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds hz)
  have hi {z : E} (hz : z ∈ e.target) : (mfderiv 𝓘(ℝ,E) I e.symm z).IsInvertible := by
    simpa only [I.range_eq_univ, mfderivWithin_univ] using isInvertible_mfderivWithin_extChartAt_symm hz
  have hV (Z : SmoothVectorField I (M := M)) : DifferentiableAt ℝ (V Z) p :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mp ((Z.contMDiff (e.symm p)).mpullback_vectorField_preimage
      (he hp) (hi hp) (by simp))).differentiableAt (by simp)
  have hg : ContDiffAt ℝ ∞ g p := contMDiffAt_iff_contDiffAt.mp ((hf _).comp p (he hp))
  let d (Z : SmoothVectorField I (M := M)) (q : M) := mfderiv I 𝓘(ℝ) f q (Z q)
  have hd (Z) : ContMDiff I 𝓘(ℝ) ∞ (d Z) :=
    Lib.ReebFlow.contMDiff_oneForm_apply (gaugeDifferential hf) Z
  have hc (Z) : d Z ∘ e.symm =ᶠ[𝓝 p] fun z ↦ fderiv ℝ g z (V Z z) := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
    exact (vectorField_action_in_chart ((he hz).mdifferentiableAt (by simp)) (hi hz)
      ((hf _).mdifferentiableAt (by simp)) (⇑Z)).symm
  have hcalc (Z W) : mfderiv I 𝓘(ℝ) (d Z) x (W x) =
      fderiv ℝ g p (fderiv ℝ (V Z) p (V W p)) + fderiv ℝ (fderiv ℝ g) p (V W p) (V Z p) := by
    have h := vectorField_action_in_chart ((he hp).mdifferentiableAt (by simp)) (hi hp)
      ((hd Z _).mdifferentiableAt (by simp)) (⇑W)
    rw [show e.symm p = x from extChartAt_to_inv _] at h
    rw [← h, (hc Z).fderiv_eq, fderiv_clm_apply
      ((hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero) (hV Z)]
    rfl
  have hbr := vectorField_action_in_chart ((he hp).mdifferentiableAt (by simp)) (hi hp)
    ((hf _).mdifferentiableAt (by simp)) (mlieBracket I (⇑X) (⇑Y))
  rw [mpullback_mlieBracket (X.contMDiff.mdifferentiable (by simp) _)
    (Y.contMDiff.mdifferentiable (by simp) _) (he hp) (by simp),
    ← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ,
    lieBracket_eq] at hbr
  change fderiv ℝ g p (fderiv ℝ (V Y) p (V X p) - fderiv ℝ (V X) p (V Y p)) = _ at hbr
  rw [show e.symm p = x from extChartAt_to_inv _, map_sub] at hbr
  change (mfderiv I 𝓘(ℝ) f x (mlieBracket I (⇑X) (⇑Y) x) : ℝ) =
    @Sub.sub ℝ _ (mfderiv I 𝓘(ℝ) (d Y) x (X x)) (mfderiv I 𝓘(ℝ) (d X) x (Y x))
  rw [← hbr, hcalc, hcalc, (hg.isSymmSndFDerivAt (by simp)).eq (V X p) (V Y p)]
  exact (add_sub_add_right_eq_sub _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Local scalar gauge changes whose differentials agree on overlaps descend to a
global primitive of the same two-form. -/
theorem exists_primitive_of_compatible_gauges [FiniteDimensional ℝ E] [I.Boundaryless]
    {κ : Type*} (U : κ → Set M) (ho : ∀ k, IsOpen (U k)) (hc : ∀ x, ∃ k, x ∈ U k)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hd : IsExteriorDerivative I P F)
    (g : κ → M → ℝ) (hg : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (g k))
    (heq : ∀ k l x, x ∈ U k → x ∈ U l →
      mfderiv I 𝓘(ℝ) (g k) x = mfderiv I 𝓘(ℝ) (g l) x) :
    ∃ Q : OneForm I (M := M), IsExteriorDerivative I Q F ∧
      ∀ k x, x ∈ U k → Q x = P x - (gaugeDifferential (hg k)) x := by
  classical
  let idx (x : M) := (hc x).choose
  let d (k : κ) := gaugeDifferential (hg k)
  let Q (x : M) : TangentSpace I x →L[ℝ] ℝ := P x - d (idx x) x
  have hmem (x : M) : x ∈ U (idx x) := (hc x).choose_spec
  have hq (k : κ) {x : M} (hx : x ∈ U k) : Q x = P x - d k x := by
    exact congrArg (fun T : TangentSpace I x →L[ℝ] ℝ ↦ P x - T) (heq _ k x (hmem x) hx)
  let q : OneForm I (M := M) := ⟨Q, by
    intro x
    have h := (P.contMDiff x).sub_section ((d (idx x)).contMDiff x)
    apply h.congr_of_eventuallyEq
    filter_upwards [(ho _).mem_nhds (hmem x)] with y hy
    change (⟨y,Q y⟩ : TotalSpace (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)) = _
    rw [hq _ hy]
    rfl⟩
  refine ⟨q, ?_, fun k _ hx ↦ hq k hx⟩
  intro X Y x
  let k := idx x
  have hcalc (Z : SmoothVectorField I (M := M)) :
      mvfderiv I (fun y ↦ q y (Z y)) x =
      mvfderiv I (fun y ↦ P y (Z y)) x - mvfderiv I (fun y ↦ d k y (Z y)) x := by
    have he : (fun y ↦ q y (Z y)) =ᶠ[𝓝 x] fun y ↦ P y (Z y) - d k y (Z y) := by
      filter_upwards [(ho k).mem_nhds (hmem x)] with y hy
      exact DFunLike.congr_fun (hq k hy) (Z y)
    have he' : mvfderiv I (fun y ↦ q y (Z y)) x = mvfderiv I (fun y ↦ P y (Z y) - d k y (Z y)) x := he.mfderiv_eq
    rw [he']
    exact mvfderiv_sub ((Lib.ReebFlow.contMDiff_oneForm_apply P Z).mdifferentiable (by simp) x)
      ((Lib.ReebFlow.contMDiff_oneForm_apply (d k) Z).mdifferentiable (by simp) x)
  have hF := hd X Y x
  have hcomm := gaugeDifferential_commutator (hg k) X Y x
  have heqx := DFunLike.congr_fun (hq k (hmem x)) (mlieBracket I (⇑X) (⇑Y) x)
  change F x (X x) (Y x) = @Sub.sub ℝ _
    (@Sub.sub ℝ _ (mvfderiv I (fun y ↦ q y (Y y)) x (X x))
      (mvfderiv I (fun y ↦ q y (X y)) x (Y x))) (Q x (mlieBracket I (⇑X) (⇑Y) x))
  rw [hcalc, hcalc, heqx]
  dsimp only [d] at *
  simp only [sub_apply] at *
  let b := mlieBracket I (⇑X) (⇑Y) x
  let v (a : OneForm I (M := M)) (Z W : SmoothVectorField I (M := M)) : ℝ :=
    mvfderiv I (fun y ↦ a y (Z y)) x (W x)
  change F x (X x) (Y x) = v P Y X - v P X Y - P x b at hF
  change d k x b = v (d k) Y X - v (d k) X Y at hcomm
  change F x (X x) (Y x) = v P Y X - v (d k) Y X - (v P X Y - v (d k) X Y) - (P x b - d k x b)
  linarith

end Submission.Lib.GaugePatching
