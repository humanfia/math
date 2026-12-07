import Mathlib

/-! # Finite-dimensional stabilization of analytic equations with affine forcing -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart

open Function Set Filter ContinuousLinearMap
open scoped ContDiff Topology

variable {X Y P W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Forgetting finitely many coordinates is Fredholm. -/
theorem fredholm_fst (P W : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    (fst ℝ P W).IsFredholm := by
  let B := fst ℝ P W
  have h : FiniteDimensional ℝ B.ker := by
    change FiniteDimensional ℝ (LinearMap.fst ℝ P W).ker
    rw [← LinearMap.range_inr]
    infer_instance
  exact Topology.IsQuotientMap.isFredholm (f := B) isQuotientMap_fst
    (B.closedComplemented_ker_of_rightInverse (inl ℝ P W) (fun _ => rfl)) h

theorem fredholm_finite_extension {T : X →L[ℝ] Y} (hT : T.IsFredholm) (J : W →L[ℝ] Y) :
    (T.coprod J).IsFredholm := by
  have h := hT.comp (fredholm_fst X W)
  exact h.add_hasFiniteRange (v := J.comp (snd ℝ X W))
    (LinearMap.HasFiniteRange.comp_left (LinearMap.HasFiniteRange.of_isNoetherian_rng (f := (snd ℝ X W).toLinearMap)) _)

/-- A stabilized analytic Fredholm equation has charts with an unrestricted
forcing parameter and finitely many real coordinates. The parameter output
differs from the free parameter by a correction in the finite space of
stabilizing directions. The chart covers all nearby solutions. -/
theorem affine_forcing_chart [CompleteSpace X] [CompleteSpace Y]
    {f : X → Y} (hf : ContDiffAt ℝ ω f 0) (hf₀ : f 0 = 0)
    {T : X →L[ℝ] Y} (hT : HasFDerivAt f T 0) (hFred : T.IsFredholm)
    (Q : P →L[ℝ] Y) (A : W →L[ℝ] P) (onto : Surjective (T.coprod (Q.comp A))) :
    ∃ (d : ℕ) (O : Set (P × (Fin d → ℝ))) (φ : P × (Fin d → ℝ) → P × X),
      IsOpen O ∧ 0 ∈ O ∧
      (∀ z ∈ O, ContDiffAt ℝ ω φ z ∧ f (φ z).2 = Q (φ z).1 ∧
        (fderiv ℝ (fun y => (φ y).1) z).IsFredholm) ∧
      ∀ᶠ z in 𝓝 (0 : P × X), f z.2 = Q z.1 → ∃ v ∈ O, φ v = z := by
  let D := T.coprod (Q.comp A)
  have hD := fredholm_finite_extension hFred (Q.comp A)
  let : FiniteDimensional ℝ D.ker := hD.finite_ker
  let d := Module.finrank ℝ D.ker
  let B : D.ker ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ D.ker).equivFun.toContinuousLinearEquiv
  let k := hD.closedComplemented_ker.choose
  have hk := hD.closedComplemented_ker.choose_spec
  let N := D.equivProdOfSurjectiveOfIsCompl k (LinearMap.range_eq_top.mpr onto)
    (LinearMap.range_eq_of_proj hk) (LinearMap.isCompl_of_proj hk)
  let G (u : X × W) := f u.1 + Q (A u.2)
  let H (u : X × W) := (G u, k u)
  have hG : ContDiffAt ℝ ω G 0 :=
    (hf.comp 0 contDiffAt_fst).add ((Q.comp A).contDiff.contDiffAt.comp 0 contDiffAt_snd)
  have hdG : HasFDerivAt G D 0 := by
    have h₁ : HasFDerivAt (fun u : X × W => f u.1) (T.comp (fst ℝ X W)) 0 :=
      HasFDerivAt.comp (0 : X × W) (show HasFDerivAt f T (Prod.fst (0 : X × W)) from hT) hasFDerivAt_fst
    exact h₁.add ((Q.comp A).hasFDerivAt.comp _ hasFDerivAt_snd)
  have hH : ContDiffAt ℝ ω H 0 := hG.prodMk k.contDiff.contDiffAt
  have hdH : HasFDerivAt H N.toContinuousLinearMap 0 := hdG.prodMk k.hasFDerivAt
  let e := hH.toOpenPartialHomeomorph H hdH (by simp)
  have e₀ : e 0 = 0 := by change (f 0 + Q (A 0), k 0) = _; simp [hf₀]
  have se : (0 : X × W) ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hdH (by simp)
  have te : (0 : Y × D.ker) ∈ e.target := e₀ ▸ e.map_source se
  have ha : ContDiffAt ℝ ω e.symm 0 := e₀ ▸ hH.to_localInverse hdH (by simp)
  let L := Q.prodMap B.symm.toContinuousLinearMap
  let ψ (z : P × (Fin d → ℝ)) := e.symm (L z)
  let φ (z : P × (Fin d → ℝ)) := (z.1 - A (ψ z).2, (ψ z).1)
  have hψ : ContDiffAt ℝ ω ψ 0 := (show ContDiffAt ℝ ω e.symm (L 0) from L.map_zero ▸ ha).comp 0 L.contDiff.contDiffAt
  obtain ⟨O,hO,hOp,hO₀⟩ := mem_nhds_iff.mp <|
    inter_mem (hψ.eventually (by simp)) (L.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (L.map_zero ▸ te)))
  refine ⟨d,O,φ,hOp,hO₀,?_,?_⟩
  · intro z hz
    obtain ⟨hzψ,ht⟩ := hO hz
    change ContDiffAt ℝ ω ψ z at hzψ
    have hπ := contDiffAt_fst (𝕜 := ℝ) (n := ω) (p := z) |>.sub
      (A.contDiff.contDiffAt.comp z hzψ.snd)
    have he := congrArg Prod.fst (e.right_inv ht)
    change f (ψ z).1 + Q (A (ψ z).2) = Q z.1 at he
    refine ⟨hπ.prodMk hzψ.fst, ?_, ?_⟩
    · change f (ψ z).1 = Q (z.1 - A (ψ z).2)
      rw [map_sub,eq_sub_iff_add_eq]
      exact he
    · have hd := hasFDerivAt_fst (𝕜 := ℝ) (p := z) |>.sub
        (A.hasFDerivAt.comp z (hzψ.snd.differentiableAt (by simp)).hasFDerivAt)
      rw [show fderiv ℝ (fun y => (φ y).1) z = _ from hd.fderiv]
      rw [sub_eq_add_neg]
      apply (fredholm_fst P (Fin d → ℝ)).add_hasFiniteRange
      exact (LinearMap.HasFiniteRange.comp_left LinearMap.HasFiniteRange.of_isNoetherian_rng _).neg
  · let u (z : P × X) := (z.2, (0 : W))
    let v (z : P × X) := (z.1, B (k (u z)))
    have hu : Continuous u := continuous_snd.prodMk continuous_const
    have hv : Continuous v := continuous_fst.prodMk (B.continuous.comp (k.continuous.comp hu))
    have hu₀ : u 0 = 0 := rfl
    have hv₀ : v 0 = 0 := by simp [v,hu₀]
    filter_upwards [hu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hu₀ ▸ se)),
      hv.continuousAt.preimage_mem_nhds (hOp.mem_nhds (hv₀ ▸ hO₀))] with z hzu hzv
    intro eq
    have he : L (v z) = e (u z) := by
      change (Q z.1,B.symm (B (k (u z)))) = (f z.2 + Q (A 0),k (u z))
      simp [eq]
    have hψz : ψ (v z) = u z := (congrArg e.symm he).trans (e.left_inv hzu)
    refine ⟨v z,hzv,?_⟩
    simp [φ,hψz,v,u]
end Submission.Obl.Weinstein__irreducibleSliceProjectionChart
