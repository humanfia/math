-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, MorseCongruence.lean.
-- Adapted from this LOT tree, o060/x0148 at 0be34a4, MorseCongruence.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.TaylorForm

/-! Smooth congruence of a varying nondegenerate symmetric quadratic form. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseCongruence

open Filter Set Topology
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "B" => V →L[ℝ] V →L[ℝ] ℝ

private local instance formEndNorm : NormedAddCommGroup (B →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := B) (F := B)

private local instance formEndSpace : NormedSpace ℝ (B →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := B) (F := B) (𝕜' := ℝ)

variable (q : V ≃L[ℝ] (V →L[ℝ] ℝ))

private def linearPart : B →L[ℝ] (V →L[ℝ] V) :=
  (1/2:ℝ) • ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) V q.symm.toContinuousLinearMap

private def leftPart : B →L[ℝ] B :=
  (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) q.toContinuousLinearMap).comp (linearPart q))

private def tensor (q : V ≃L[ℝ] (V →L[ℝ] ℝ)) : B →L[ℝ] B →L[ℝ] B :=
  ContinuousLinearMap.bilinearComp (E' := B) (F' := V →L[ℝ] V) (G' := B)
    (E'' := B) (F'' := B) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
    (σ₁' := RingHom.id ℝ) (σ₂' := RingHom.id ℝ) (σ₁₃' := RingHom.id ℝ) (σ₂₃' := RingHom.id ℝ)
    (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ)) (leftPart q) (linearPart q)

private theorem tensor_apply (b c : B) : tensor q b c = (leftPart q b).comp (linearPart q c) := rfl

/-- The linear term in the congruence equation is the identity. -/
def correction (b : B) : B := b + (leftPart q b).comp (linearPart q b)

private theorem quadratic_inverse {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (A : W →L[ℝ] W →L[ℝ] W) :
    ∃ g : W → W, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ k in 𝓝 (0:W), g k + A (g k) (g k) = k) ∧
      (∀ᶠ b in 𝓝 (0:W), g (b + A b b) = b) := by
  let F (b : W) := b + A b b
  have hF : F 0 = 0 := by simp [F]
  have hs : ContDiffAt ℝ ∞ F 0 :=
    (contDiff_id.add (A.contDiff.clm_apply contDiff_id)).contDiffAt
  have h₀ : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ W : W →L[ℝ] W) 0 := by
    have he := A.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) (0:W))
    simpa [F,Pi.add_def,Function.id_def] using (hasFDerivAt_id (𝕜 := ℝ) (0:W)).add he
  have ht := hs.hasStrictFDerivAt hd h₀
  refine ⟨hs.localInverse hd h₀, ?_, ?_, ?_, ?_⟩
  · simpa only [hF] using hs.localInverse_apply_image hd h₀
  · simpa only [hF] using hs.to_localInverse hd h₀
  · change ∀ᶠ k in 𝓝 (0:W), F (ht.localInverse F _ 0 k) = k
    simpa only [hF] using ht.eventually_right_inverse
  · exact ht.eventually_left_inverse

/-- A perturbation of the tensor gives exactly the pullback along the corrected coordinates. -/
theorem quadratic_identity (hs : ∀ x y, q x y = q y x) (b : B) (x : V) :
    q (x+linearPart q b x) (x+linearPart q b x) = q x x + correction q b x x := by
  have h : q (linearPart q b x) x = (1/2:ℝ)*b x x := by
    simp [linearPart]
  change q (x+linearPart q b x) (x+linearPart q b x) =
    q x x + (b x x + q (linearPart q b x) (linearPart q b x))
  simp only [map_add,add_apply]
  rw [hs x (linearPart q b x),h]
  ring

/-- A smooth local inverse, including a neighborhood of uniqueness on the tensor side. -/
theorem inverse_exists : ∃ g : B → B, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
    (∀ᶠ k in 𝓝 (0:B), correction q (g k) = k) ∧
    (∀ᶠ b in 𝓝 (0:B), g (correction q b) = b) := by
  obtain ⟨g,hg0,hgs,hr,hl⟩ := quadratic_inverse (W := B) (tensor q)
  refine ⟨g,hg0,hgs,?_,?_⟩
  · filter_upwards [hr] with k hk
    simpa only [correction,tensor_apply] using hk
  · filter_upwards [hl] with b hb
    simpa only [correction,tensor_apply] using hb

/-- Pull a bilinear form back along a real linear isometry. -/
def pull (U : V ≃ₗᵢ[ℝ] V) (b : B) : B :=
  b.bilinearComp U.toContinuousLinearEquiv.toContinuousLinearMap U.toContinuousLinearEquiv.toContinuousLinearMap

private theorem pull_norm (U : V ≃ₗᵢ[ℝ] V) (b : B) : ‖pull U b‖ ≤ ‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ (E := V) (F := V) (G := ℝ) (pull U b) (norm_nonneg b)
  intro x y
  change ‖b (U x) (U y)‖ ≤ _
  simpa only [U.norm_map] using b.le_opNorm₂ (U x) (U y)

private theorem linearPart_pair (b : B) (v w : V) :
    q (linearPart q b v) w = (1/2:ℝ) * b v w := by simp [linearPart]

private theorem linearPart_transport (U : V ≃ₗᵢ[ℝ] V) (pres : ∀ x y, q (U x) (U y) = q x y)
    (b : B) (x : V) : U (linearPart q (pull U b) x) = linearPart q b (U x) := by
  apply q.injective
  ext w
  obtain ⟨z,rfl⟩ := U.surjective w
  rw [pres,linearPart_pair,linearPart_pair]
  rfl

private theorem correction_pull (U : V ≃ₗᵢ[ℝ] V) (pres : ∀ x y, q (U x) (U y) = q x y)
    (b : B) : correction q (pull U b) = pull U (correction q b) := by
  ext x y
  change b (U x) (U y) + q (linearPart q (pull U b) y) (linearPart q (pull U b) x) =
    b (U x) (U y) + q (linearPart q b (U y)) (linearPart q b (U x))
  rw [← linearPart_transport q U pres b x,← linearPart_transport q U pres b y,pres]

private theorem inverse_natural {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F g : W → W) (h0 : g 0 = 0) (hs : ContinuousAt g 0)
    (hr : ∀ᶠ k in 𝓝 (0:W), F (g k) = k) (hl : ∀ᶠ b in 𝓝 (0:W), g (F b) = b) :
    ∀ᶠ k in 𝓝 (0:W), ∀ P : W → W, (∀ b, ‖P b‖ ≤ ‖b‖) →
      (∀ b, F (P b) = P (F b)) → g (P k) = P (g k) := by
  obtain ⟨ε,hε,hlocal⟩ := Metric.eventually_nhds_iff.mp hl
  have hp : ‖g 0‖ < ε := by simpa only [h0,norm_zero] using hε
  have small : ∀ᶠ k in 𝓝 (0:W), ‖g k‖ < ε := hs.norm.eventually_lt continuousAt_const hp
  filter_upwards [hr,small] with k hk hsmall P hn hc
  have hd : dist (P (g k)) 0 < ε := by
    rw [dist_zero_right]
    exact (hn (g k)).trans_lt hsmall
  have h := hlocal hd
  rwa [hc,hk] at h

/-- The same neighborhood works for all isometric symmetries of the form. -/
theorem invariant_inverse : ∃ g : B → B, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
    (∀ᶠ k in 𝓝 (0:B), correction q (g k) = k) ∧ (∀ᶠ k in 𝓝 (0:B),
      ∀ U : V ≃ₗᵢ[ℝ] V, (∀ x y, q (U x) (U y) = q x y) → g (pull U k) = pull U (g k)) := by
  obtain ⟨g,h0,hs,hr,hl⟩ := inverse_exists q
  have h := inverse_natural (W := B) (correction q) g h0 hs.continuousAt hr hl
  refine ⟨g,h0,hs,hr,?_⟩
  filter_upwards [h] with k hk U hU
  exact hk (pull U) (pull_norm U) (correction_pull q U hU)

/-- A local congruence commuting with every isometric symmetry of the varying forms. -/
theorem equivariant_coordinates [CompleteSpace V] (hs : ∀ x y, q x y = q y x) {K : V → B}
    (hK : ContDiffAt ℝ ∞ K 0) (hzero : K 0 = q.toContinuousLinearMap) :
    ∃ e : OpenPartialHomeomorph V V, 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffAt ℝ ∞ e 0 ∧ ContDiffAt ℝ ∞ e.symm 0 ∧
      (∀ᶠ x in 𝓝 (0:V), K x x x = q (e x) (e x)) ∧ (∀ᶠ x in 𝓝 (0:V),
        ∀ U : V ≃ₗᵢ[ℝ] V, (∀ a b, q (U a) (U b) = q a b) →
        (∀ a b, K (U x) (U a) (U b) = K x a b) → e (U x) = U (e x)) := by
  obtain ⟨g,hg0,hgs,hr,hnat⟩ := invariant_inverse q
  let k (x : V) : B := K x - q.toContinuousLinearMap
  have hk : ContDiffAt ℝ ∞ k 0 := hK.sub contDiffAt_const
  have hk0 : k 0 = 0 := by
    ext v w
    simp [k,hzero]
  let m (x : V) := linearPart q (g (k x))
  have hgk : ContDiffAt ℝ ∞ (g ∘ k) 0 := (hk0.symm ▸ hgs).comp 0 hk
  have hlin := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := B) (F := V →L[ℝ] V)
    (n := ∞) (linearPart q)
  have hm : ContDiffAt ℝ ∞ m 0 := hlin.contDiffAt.comp 0 hgk
  have hm0 : m 0 = 0 := by simp [m,hk0,hg0]
  let u (x : V) := x + m x x
  have hu : ContDiffAt ℝ ∞ u 0 := contDiffAt_id.add (hm.clm_apply contDiffAt_id)
  have h₀ : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : HasFDerivAt u (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) 0 := by
    have he := (hm.differentiableAt h₀).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) (0:V))
    simpa [u,Pi.add_def,Function.id_def,hm0] using (hasFDerivAt_id (𝕜 := ℝ) (0:V)).add he
  let e := hu.toOpenPartialHomeomorph u hd h₀
  have h0 : u 0 = 0 := by simp [u]
  have ht : Tendsto k (𝓝 0) (𝓝 0) := hk0 ▸ hk.continuousAt.tendsto
  refine ⟨e,hu.mem_toOpenPartialHomeomorph_source hd h₀,h0,hu,?_,?_,?_⟩
  · change ContDiffAt ℝ ∞ (hu.localInverse hd h₀) 0
    simpa only [h0] using hu.to_localInverse hd h₀
  · filter_upwards [ht.eventually hr] with x hx
    change K x x x = q (u x) (u x)
    have eq := quadratic_identity q hs (g (k x)) x
    rw [hx] at eq
    calc K x x x = q x x + k x x x := by simp [k]
         _ = q (u x) (u x) := eq.symm

  · filter_upwards [ht.eventually hnat] with x hx U hU hcov
    have hUs (a b : V) : q (U.symm a) (U.symm b) = q a b := by
      simpa only [U.apply_symm_apply] using (hU (U.symm a) (U.symm b)).symm
    have hkU : k (U x) = pull U.symm (k x) := by
      ext a b
      change K (U x) a b - q a b = K x (U.symm a) (U.symm b) - q (U.symm a) (U.symm b)
      rw [hUs,← hcov (U.symm a) (U.symm b),U.apply_symm_apply,U.apply_symm_apply]
    have hmU : U.symm (m (U x) (U x)) = m x x := by
      change U.symm (linearPart q (g (k (U x))) (U x)) = linearPart q (g (k x)) x
      rw [hkU,hx U.symm hUs,linearPart_transport q U.symm hUs,U.symm_apply_apply]
    change U x + m (U x) (U x) = U (x + m x x)
    rw [map_add,← hmU,U.apply_symm_apply]

/-- A smooth coordinate map pulls the form at zero back to the given varying quadratic form. -/
theorem coordinates [CompleteSpace V] (hs : ∀ x y, q x y = q y x) {K : V → B}
    (hK : ContDiffAt ℝ ∞ K 0) (hzero : K 0 = q.toContinuousLinearMap) :
    ∃ e : OpenPartialHomeomorph V V, 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffAt ℝ ∞ e 0 ∧ ContDiffAt ℝ ∞ e.symm 0 ∧
      (∀ᶠ x in 𝓝 (0:V), K x x x = q (e x) (e x)) := by
  obtain ⟨e,hs0,h0,he,hi,eq,_⟩ := equivariant_coordinates q hs hK hzero
  exact ⟨e,hs0,h0,he,hi,eq⟩

/-- The actual potential has Morse coordinates equivariant under all its isometries fixing the center. -/
theorem equivariant_morse_chart [CompleteSpace V] (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (y : V)
    (critical : fderiv ℝ f y = 0) (regular : (fderiv ℝ (fderiv ℝ f) y).IsInvertible) :
    ∃ e : OpenPartialHomeomorph V V, 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffAt ℝ ∞ e 0 ∧ ContDiffAt ℝ ∞ e.symm 0 ∧ (∀ᶠ x in 𝓝 (0:V),
        f (y+x) = f y + (1/2:ℝ)*fderiv ℝ (fderiv ℝ f) y (e x) (e x)) ∧
        (∀ᶠ x in 𝓝 (0:V), ∀ U : V ≃ₗᵢ[ℝ] V, U y = y →
          (∀ z, f (U z) = f z) → e (U x) = U (e x)) := by
  obtain ⟨q,hq⟩ := regular
  let K (x : V) := TaylorForm.averaged f y x + TaylorForm.averaged f y x
  have hKt := TaylorForm.smooth f hf y
  have hK : ContDiffAt ℝ ∞ K 0 := (hKt.add hKt).contDiffAt
  have hK0 : K 0 = q.toContinuousLinearMap := by
    ext v w
    simp only [K,TaylorForm.at_zero,hq,add_apply,smul_apply,smul_eq_mul]
    ring
  have symm (v w : V) : q v w = q w v := by
    change q.toContinuousLinearMap v w = q.toContinuousLinearMap w v
    rw [hq]
    exact hf.contDiffAt.isSymmSndFDerivAt (by simp) v w
  obtain ⟨e,he0,he,hs,hi,hr,hnat⟩ := equivariant_coordinates q symm hK hK0
  refine ⟨e,he0,he,hs,hi,?_,?_⟩
  · filter_upwards [hr] with x hx
    have hx' : TaylorForm.averaged f y x x x + TaylorForm.averaged f y x x x =
        fderiv ℝ (fderiv ℝ f) y (e x) (e x) := by
      rw [← hq]
      exact hx
    rw [TaylorForm.expansion f hf,critical]
    change f y + 0 + TaylorForm.averaged f y x x x = _
    linarith
  · filter_upwards [hnat] with x hx U hy hinv
    let L := U.toContinuousLinearEquiv.toContinuousLinearMap
    have ht (z a b : V) : K (U z) (U a) (U b) = K z a b := by
      have hv := TaylorForm.invariant f hf L hinv y hy z a b
      exact congrArg (fun r : ℝ => r+r) hv
    apply hx U _ (ht x)
    intro a b
    change q.toContinuousLinearMap (U a) (U b) = q.toContinuousLinearMap a b
    rw [← hK0]
    simpa only [map_zero] using ht 0 a b

/-- Morse coordinates at a nondegenerate critical point, with the actual Hessian as quadratic form. -/
theorem morse_chart [CompleteSpace V] (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (y : V)
    (critical : fderiv ℝ f y = 0) (regular : (fderiv ℝ (fderiv ℝ f) y).IsInvertible) :
    ∃ e : OpenPartialHomeomorph V V, 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffAt ℝ ∞ e 0 ∧ ContDiffAt ℝ ∞ e.symm 0 ∧ (∀ᶠ x in 𝓝 (0:V),
        f (y+x) = f y + (1/2:ℝ)*fderiv ℝ (fderiv ℝ f) y (e x) (e x)) := by
  obtain ⟨e,hs,h0,he,hi,eq,_⟩ := equivariant_morse_chart f hf y critical regular
  exact ⟨e,hs,h0,he,hi,eq⟩

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseCongruence
