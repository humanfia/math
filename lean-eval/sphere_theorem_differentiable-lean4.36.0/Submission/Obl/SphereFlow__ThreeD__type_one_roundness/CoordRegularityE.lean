import Mathlib
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CoordRegularity

-- as in Mathlib's own build configuration; needed for instances on `E →L E →L E →L ℝ`
set_option maxSynthPendingDepth 3

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordRegularityE

open MeasureTheory Set intervalIntegral Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Transport along a continuous linear equivalence -/

omit [FiniteDimensional ℝ E] in
/-- The derivative of `e ∘ z` is `e` applied to the derivative of `z` (also where `z` is not
differentiable, both sides being `0` there). -/
theorem deriv_comp_equiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (z : ℝ → E) (s : ℝ) :
    deriv (fun r => e (z r)) s = e (deriv z s) := by
  change fderiv ℝ (e ∘ z) s 1 = e (fderiv ℝ z s 1)
  rw [e.comp_fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- `CoordRegularity.regularity_of_energy_min`, transported along a continuous linear
equivalence `e : E ≃L[ℝ] F` with a finite-dimensional inner product space `F`. -/
theorem regularity_of_energy_min_of_equiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (e : E ≃L[ℝ] F)
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (hsymm : ∀ y ∈ U, ∀ v w, G y v w = G y w v)
    (hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < G y v v)
    (y : ℝ → E) (K : NNReal) (hlip : LipschitzOnWith K y (Icc a b))
    (hyU : ∀ s ∈ Icc a b, y s ∈ U)
    (hmin : ∀ z : ℝ → E, ∀ Kz : NNReal, LipschitzOnWith Kz z (Icc a b) → z a = y a →
      z b = y b → (∀ s ∈ Icc a b, z s ∈ U) →
      ∫ s in a..b, G (y s) (deriv y s) (deriv y s) ≤ ∫ s in a..b, G (z s) (deriv z s) (deriv z s)) :
    ContDiffOn ℝ (⊤ : ℕ∞) y (Ioo a b) ∧
      ∀ s ∈ Ioo a b, ∀ w : E,
        HasDerivAt (fun r => G (y r) (deriv y r) w)
          ((1 / 2 : ℝ) * fderiv ℝ G (y s) w (deriv y s) (deriv y s)) s := by
  -- the transported form field `G' u x x' = G (e⁻¹ u) (e⁻¹ x) (e⁻¹ x')`
  obtain ⟨B, hBdef⟩ : ∃ B : (E →L[ℝ] E →L[ℝ] ℝ) ≃L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ),
      B = e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) := ⟨_, rfl⟩
  have hB : ∀ (T : E →L[ℝ] E →L[ℝ] ℝ) (x x' : F), B T x x' = T (e.symm x) (e.symm x') := by
    intro T x x'
    rw [hBdef]
    rfl
  obtain ⟨G', hG'def⟩ : ∃ G' : F → F →L[ℝ] F →L[ℝ] ℝ, G' = fun u => B (G (e.symm u)) :=
    ⟨_, rfl⟩
  have hG'apply : ∀ u x x' : F, G' u x x' = G (e.symm u) (e.symm x) (e.symm x') := by
    intro u x x'
    rw [hG'def]
    exact hB _ x x'
  obtain ⟨U', hU'def⟩ : ∃ U' : Set F, U' = e.symm ⁻¹' U := ⟨_, rfl⟩
  have hU' : IsOpen U' := by
    rw [hU'def]
    exact hU.preimage e.symm.continuous
  have hG' : ContDiffOn ℝ (⊤ : ℕ∞) G' U' := by
    rw [hG'def, hU'def]
    exact B.contDiff.comp_contDiffOn (hG.comp e.symm.contDiff.contDiffOn fun u hu => hu)
  have hsymm' : ∀ u ∈ U', ∀ v w, G' u v w = G' u w v := by
    intro u hu v w
    rw [hU'def] at hu
    rw [hG'apply, hG'apply]
    exact hsymm _ hu _ _
  have hpos' : ∀ u ∈ U', ∀ v, v ≠ 0 → 0 < G' u v v := by
    intro u hu v hv
    rw [hU'def] at hu
    rw [hG'apply]
    refine hpos _ hu _ ?_
    intro h
    apply hv
    simpa using congrArg e h
  -- the transported curve
  obtain ⟨y', hy'def⟩ : ∃ y' : ℝ → F, y' = fun s => e (y s) := ⟨_, rfl⟩
  have hyy' : ∀ s, e.symm (y' s) = y s := by
    intro s
    rw [hy'def]
    exact e.symm_apply_apply _
  have hlip' : LipschitzOnWith (‖(e : E →L[ℝ] F)‖₊ * K) y' (Icc a b) := by
    rw [hy'def]
    exact e.lipschitzWith.comp_lipschitzOnWith hlip
  have hyU' : ∀ s ∈ Icc a b, y' s ∈ U' := by
    intro s hs
    rw [hU'def, mem_preimage, hyy']
    exact hyU s hs
  have hdy' : ∀ s, deriv y' s = e (deriv y s) := by
    intro s
    rw [hy'def]
    exact deriv_comp_equiv e y s
  have hint : ∀ s, G' (y' s) (deriv y' s) (deriv y' s) = G (y s) (deriv y s) (deriv y s) := by
    intro s
    rw [hdy', hG'apply, hyy', e.symm_apply_apply]
  -- minimality is transported
  have hmin' : ∀ z' : ℝ → F, ∀ Kz : NNReal, LipschitzOnWith Kz z' (Icc a b) → z' a = y' a →
      z' b = y' b → (∀ s ∈ Icc a b, z' s ∈ U') →
      CoordRegularity.energy G' y' a b ≤ CoordRegularity.energy G' z' a b := by
    intro z' Kz hz' hza hzb hzU
    obtain ⟨z, hzdef⟩ : ∃ z : ℝ → E, z = fun s => e.symm (z' s) := ⟨_, rfl⟩
    have hz : LipschitzOnWith (‖(e.symm : F →L[ℝ] E)‖₊ * Kz) z (Icc a b) := by
      rw [hzdef]
      exact e.symm.lipschitzWith.comp_lipschitzOnWith hz'
    have hza' : z a = y a := by
      rw [hzdef]
      show e.symm (z' a) = y a
      rw [hza, hyy']
    have hzb' : z b = y b := by
      rw [hzdef]
      show e.symm (z' b) = y b
      rw [hzb, hyy']
    have hzU' : ∀ s ∈ Icc a b, z s ∈ U := by
      intro s hs
      have h := hzU s hs
      rw [hU'def, mem_preimage] at h
      rw [hzdef]
      exact h
    have h := hmin z _ hz hza' hzb' hzU'
    have hdz : ∀ s, deriv z s = e.symm (deriv z' s) := by
      intro s
      rw [hzdef]
      exact deriv_comp_equiv e.symm z' s
    have hz'int : ∀ s, G' (z' s) (deriv z' s) (deriv z' s) =
        G (z s) (deriv z s) (deriv z s) := by
      intro s
      rw [hdz, hG'apply, hzdef]
    unfold CoordRegularity.energy
    simp only [hint, hz'int]
    exact h
  obtain ⟨h1, h2⟩ := CoordRegularity.regularity_of_energy_min hab hU' G' hG' hsymm' hpos' y' _
    hlip' hyU' hmin'
  refine ⟨?_, ?_⟩
  · -- smoothness: `y = e⁻¹ ∘ y'`
    have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => e.symm (y' s)) (Ioo a b) :=
      e.symm.contDiff.comp_contDiffOn h1
    exact h3.congr fun s _ => (hyy' s).symm
  · -- the Euler-Lagrange equation, tested against `e w`
    intro s hs w
    have h3 := h2 s hs (e w)
    have hfun : (fun r => G' (y' r) (deriv y' r) (e w)) = fun r => G (y r) (deriv y r) w := by
      funext r
      rw [hdy', hG'apply, hyy', e.symm_apply_apply, e.symm_apply_apply]
    have hGd : HasFDerivAt G (fderiv ℝ G (y s)) (y s) :=
      ((hG.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hyU s (Ioo_subset_Icc_self hs)))).hasFDerivAt
    have hGd' : HasFDerivAt G (fderiv ℝ G (y s)) (e.symm (y' s)) := by
      rw [hyy']
      exact hGd
    have hG'd : HasFDerivAt G'
        ((B : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ)).comp
          ((fderiv ℝ G (y s)).comp (e.symm : F →L[ℝ] E))) (y' s) := by
      rw [hG'def]
      exact B.hasFDerivAt.comp (y' s) (hGd'.comp (y' s) e.symm.hasFDerivAt)
    have hval : fderiv ℝ G' (y' s) (e w) (deriv y' s) (deriv y' s) =
        fderiv ℝ G (y s) w (deriv y s) (deriv y s) := by
      rw [hG'd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hB,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, hdy',
        e.symm_apply_apply]
    rw [hfun, hval] at h3
    exact h3

/-- (1) `CoordRegularity.regularity_of_energy_min` for a finite-dimensional normed space. -/
theorem regularity_of_energy_min {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (hsymm : ∀ y ∈ U, ∀ v w, G y v w = G y w v)
    (hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < G y v v)
    (y : ℝ → E) (K : NNReal) (hlip : LipschitzOnWith K y (Icc a b))
    (hyU : ∀ s ∈ Icc a b, y s ∈ U)
    (hmin : ∀ z : ℝ → E, ∀ Kz : NNReal, LipschitzOnWith Kz z (Icc a b) → z a = y a →
      z b = y b → (∀ s ∈ Icc a b, z s ∈ U) →
      ∫ s in a..b, G (y s) (deriv y s) (deriv y s) ≤ ∫ s in a..b, G (z s) (deriv z s) (deriv z s)) :
    ContDiffOn ℝ (⊤ : ℕ∞) y (Ioo a b) ∧
      ∀ s ∈ Ioo a b, ∀ w : E,
        HasDerivAt (fun r => G (y r) (deriv y r) w)
          ((1 / 2 : ℝ) * fderiv ℝ G (y s) w (deriv y s) (deriv y s)) s :=
  regularity_of_energy_min_of_equiv toEuclidean hab hU G hG hsymm hpos y K hlip hyU hmin

/-! ### Inverting a positive definite form -/

theorem exists_equiv_of_pos {T : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < T v v) :
    ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : E →L[ℝ] (E →L[ℝ] ℝ)) = T := by
  have hinj : Function.Injective (T : E →ₗ[ℝ] (E →L[ℝ] ℝ)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    have h1 := hpos v hne
    have h2 : T v v = 0 := by
      have : T v = 0 := hv
      rw [this, zero_apply]
    linarith
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun v => rfl

theorem apply_inverse {T : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < T v v)
    (φ : E →L[ℝ] ℝ) : T (T.inverse φ) = φ := by
  obtain ⟨e, rfl⟩ := exists_equiv_of_pos hpos
  rw [ContinuousLinearMap.inverse_equiv]
  simp

theorem injective_of_pos {T : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < T v v) :
    Function.Injective T := by
  obtain ⟨e, rfl⟩ := exists_equiv_of_pos hpos
  intro v w h
  apply e.injective
  simpa using h

theorem contDiffOn_inverse {U : Set E} (hU : IsOpen U) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < G y v v) :
    ContDiffOn ℝ ∞ (fun p => (G p).inverse) U := by
  intro p hp
  obtain ⟨e, he⟩ := exists_equiv_of_pos (hpos p hp)
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (G p) := he ▸ contDiffAt_map_inverse e
  exact (h1.comp p (hG.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt

/-! ### The geodesic field -/

/-- The geodesic acceleration field: `geodesicField G u v` is the vector `A` with
`G u A z = (1/2) * fderiv ℝ G u z v v - fderiv ℝ G u v v z` for all `z` (when `G u` is
positive definite). It is `(G u)⁻¹` applied to the functional
`z ↦ (1/2) * fderiv ℝ G u z v v - fderiv ℝ G u v v z`. -/
noncomputable def geodesicField (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : E :=
  (G u).inverse ((1 / 2 : ℝ) • ((fderiv ℝ G u).flip v).flip v - fderiv ℝ G u v v)

/-- (2) characterizing property -/
theorem geodesicField_spec (G : E → E →L[ℝ] E →L[ℝ] ℝ) {u : E}
    (hpos : ∀ v, v ≠ 0 → 0 < G u v v) (v z : E) :
    G u (geodesicField G u v) z = (1 / 2 : ℝ) * fderiv ℝ G u z v v - fderiv ℝ G u v v z := by
  unfold geodesicField
  rw [apply_inverse hpos, sub_apply, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
theorem contDiff_flipflip :
    ContDiff ℝ ∞ (fun q : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × E => (q.1.flip q.2).flip q.2) := by
  have h1 : ContDiff ℝ ∞ (fun q : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × E => q.1.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × E => q.1.flip q.2) :=
    h1.clm_apply contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun q : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × E => (q.1.flip q.2).flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff.comp h2
  exact h3.clm_apply contDiff_snd

/-- (3) smoothness -/
theorem contDiffOn_geodesicField {U : Set E} (hU : IsOpen U) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < G y v v) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : E × E => geodesicField G q.1 q.2) (U ×ˢ univ) := by
  have hGinv : ContDiffOn ℝ ∞ (fun p => (G p).inverse) U := contDiffOn_inverse hU hG hpos
  have h1 : ContDiffOn ℝ ∞ (fun q : E × E => (G q.1).inverse) (U ×ˢ univ) :=
    hGinv.comp contDiff_fst.contDiffOn (fun z hz => hz.1)
  have hD : ContDiffOn ℝ ∞ (fun q : E × E => fderiv ℝ G q.1) (U ×ˢ univ) :=
    (hG.fderiv_of_isOpen hU (le_of_eq rfl)).comp contDiff_fst.contDiffOn (fun z hz => hz.1)
  have h2 : ContDiffOn ℝ ∞ (fun q : E × E => ((fderiv ℝ G q.1).flip q.2).flip q.2)
      (U ×ˢ univ) := by
    have h := contDiff_flipflip.comp_contDiffOn (hD.prodMk contDiff_snd.contDiffOn)
    exact h
  have h3 : ContDiffOn ℝ ∞ (fun q : E × E => fderiv ℝ G q.1 q.2 q.2) (U ×ˢ univ) :=
    (hD.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn
  have h4 : ContDiffOn ℝ ∞ (fun q : E × E =>
      (1 / 2 : ℝ) • ((fderiv ℝ G q.1).flip q.2).flip q.2 - fderiv ℝ G q.1 q.2 q.2)
      (U ×ˢ univ) :=
    (h2.const_smul _).sub h3
  exact h1.clm_apply h4

set_option linter.unusedVariables false in
/-- (4) the Euler–Lagrange equation is the explicit second-order equation `y'' = Φ(y, y')`. -/
theorem hasDerivAt_deriv_of_euler_lagrange {U : Set E} (hU : IsOpen U)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (hsymm : ∀ y ∈ U, ∀ v w, G y v w = G y w v)
    (hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < G y v v)
    {J : Set ℝ} (hJ : IsOpen J) {y : ℝ → E} (hy : ContDiffOn ℝ (⊤ : ℕ∞) y J)
    (hyU : ∀ s ∈ J, y s ∈ U)
    (hEL : ∀ s ∈ J, ∀ w : E, HasDerivAt (fun r => G (y r) (deriv y r) w)
      ((1 / 2 : ℝ) * fderiv ℝ G (y s) w (deriv y s) (deriv y s)) s) :
    ∀ s ∈ J, HasDerivAt (deriv y) (geodesicField G (y s) (deriv y s)) s := by
  intro s hs
  have hJs : J ∈ 𝓝 s := hJ.mem_nhds hs
  have hyd : HasDerivAt y (deriv y s) s :=
    ((hy.differentiableOn (by simp)).differentiableAt hJs).hasDerivAt
  have hy' : ContDiffOn ℝ ∞ (deriv y) J := hy.deriv_of_isOpen hJ (le_of_eq rfl)
  have hy'd : HasDerivAt (deriv y) (deriv (deriv y) s) s :=
    ((hy'.differentiableOn (by simp)).differentiableAt hJs).hasDerivAt
  have hGd : HasFDerivAt G (fderiv ℝ G (y s)) (y s) :=
    ((hG.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hyU s hs))).hasFDerivAt
  have h1 : HasDerivAt (fun r => G (y r)) (fderiv ℝ G (y s) (deriv y s)) s :=
    hGd.comp_hasDerivAt s hyd
  -- product rule and uniqueness of the derivative
  have hkey : ∀ w : E, G (y s) (deriv (deriv y) s) w =
      (1 / 2 : ℝ) * fderiv ℝ G (y s) w (deriv y s) (deriv y s) -
        fderiv ℝ G (y s) (deriv y s) (deriv y s) w := by
    intro w
    have h2 := (h1.clm_apply hy'd).clm_apply (hasDerivAt_const s w)
    have h3 := h2.unique (hEL s hs w)
    simp only [add_apply, map_zero, add_zero] at h3
    linarith
  have hspec := geodesicField_spec G (hpos (y s) (hyU s hs)) (deriv y s)
  -- injectivity of `G (y s)`
  have heq : deriv (deriv y) s = geodesicField G (y s) (deriv y s) := by
    apply injective_of_pos (hpos (y s) (hyU s hs))
    ext w
    rw [hkey w, hspec w]
  rw [← heq]
  exact hy'd

end CoordRegularityE
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
