import Submission.P2M.Context_ed6ffd005940416f959037aa206c9dfa
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms
                                                         

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set

private theorem affineReflectHorizontal_continuous :
    Continuous affineReflectHorizontal := by
  unfold affineReflectHorizontal
  fun_prop

private theorem fixedLine_fibre_data
    (D : FixedLineHornData) (R : HornRetraction D)
    (x : ℂ) (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner) :
    Nonempty (FixedLineFibreData D R x) := by
  let a : AffinePoint := (x, 0)
  let u : ℂ × ℂ := (0, x)
  let swap : ℂ × ℂ → ℂ × ℂ := fun z ↦ (z.2, z.1)
  let f : ℂ × ℂ → ℂ := fun z ↦ (R.π (swap z)).1
  have hxcoe : (x.re : ℂ) = x := by
    apply Complex.ext
    · simp
    · simpa using hxreal.symm
  have haHorn : a ∈ R.horn := by
    simpa [a, hxcoe] using R.inner_axis_subset x.re hxinner
  have hπa : R.π a = a := by
    simpa [a, hxcoe] using R.π_axis x.re hxinner
  have hswap : swap u = a := by simp [swap, u, a]
  have hfAnalytic : AnalyticAt ℂ f u := by
    have hπ : AnalyticAt ℂ R.π a := R.π_analytic a haHorn
    have hswapAn : AnalyticAt ℂ swap u :=
      (analyticAt_snd (p := u)).prod (analyticAt_fst (p := u))
    have hcomp : AnalyticAt ℂ (R.π ∘ swap) u :=
      hπ.comp_of_eq hswapAn hswap
    exact (analyticAt_fst (p := R.π a)).comp_of_eq hcomp rfl
  let f' : (ℂ × ℂ) →L[ℂ] ℂ := fderiv ℂ f u
  have hdf : HasStrictFDerivAt f f' u := hfAnalytic.hasStrictFDerivAt
  have hpartial : f' ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro v
    have hswapDeriv : HasFDerivAt swap
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod
          (ContinuousLinearMap.fst ℂ ℂ ℂ)) u := by
      fun_prop
    have hcomp : HasFDerivAt f
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (fderiv ℂ R.π a) |>.comp
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod
              (ContinuousLinearMap.fst ℂ ℂ ℂ))) u := by
      have hπ := (R.π_analytic a haHorn).hasStrictFDerivAt.hasFDerivAt
      have hfst : HasFDerivAt (fun z : AffinePoint ↦ z.1)
          (ContinuousLinearMap.fst ℂ ℂ ℂ) (R.π a) := by fun_prop
      change HasFDerivAt (fun z : ℂ × ℂ ↦ (R.π (z.2, z.1)).1) _ u
      convert hfst.comp u (hπ.comp u hswapDeriv) using 1 <;> rfl
    rw [← hdf.hasFDerivAt.fderiv, hcomp.fderiv]
    change (fderiv ℂ R.π a (v, 0)).1 = v
    have haxis : (fderiv ℂ R.π a (1, 0)).1 = 1 := by
      simpa [a, hxcoe] using R.axis_derivative x.re hxinner
    calc
      (fderiv ℂ R.π a (v, 0)).1 =
          (fderiv ℂ R.π a (v • (1, 0))).1 := by
            congr 2
            ext <;> simp
      _ = (v • fderiv ℂ R.π a (1, 0)).1 := by rw [map_smul]
      _ = v := by simp [haxis]
  have hpartialInv : (f' ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hpartial]
    exact ContinuousLinearMap.isInvertible_equiv
      (f := ContinuousLinearEquiv.refl ℂ ℂ)
  let Φ := hdf.implicitFunctionDataOfProdDomain hpartialInv
  let ψ : ℂ → ℂ × ℂ := Φ.implicitFunction (f u)
  let Γ : ℂ → AffinePoint := fun t ↦ swap (ψ t)
  have hfu : f u = x := by simp [f, u, swap, hswap, hπa, a]
  have hψAnalytic : AnalyticAt ℂ ψ 0 := by
    have hprod : AnalyticAt ℂ Φ.prodFun Φ.pt := by
      exact hfAnalytic.prod (analyticAt_fst (p := u))
    let i : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
      Φ.leftDeriv.equivProdOfSurjectiveOfIsCompl Φ.rightDeriv
        Φ.range_leftDeriv Φ.range_rightDeriv Φ.isCompl_ker
    have hInv : AnalyticAt ℂ Φ.toOpenPartialHomeomorph.symm
        (Φ.prodFun Φ.pt) := by
      apply Φ.toOpenPartialHomeomorph.analyticAt_symm'
        Φ.pt_mem_toOpenPartialHomeomorph_source hprod
      exact Φ.hasStrictFDerivAt.hasFDerivAt.fderiv
    have hIns : AnalyticAt ℂ (fun t : ℂ ↦ (f u, t)) 0 :=
      analyticAt_const.prod analyticAt_id
    have hCenterPair : (f u, (0 : ℂ)) = Φ.prodFun Φ.pt := by
      simp [Φ, u]
    have hComp := hInv.comp_of_eq hIns hCenterPair
    change AnalyticAt ℂ (fun t : ℂ ↦
      Φ.toOpenPartialHomeomorph.symm (f u, t)) 0
    change AnalyticAt ℂ (fun t : ℂ ↦
      Φ.toOpenPartialHomeomorph.symm (f u, t)) 0 at hComp
    exact hComp
  have hΓAnalytic : AnalyticAt ℂ Γ 0 := by
    have hswapAn : AnalyticAt ℂ swap (ψ 0) :=
      (analyticAt_snd (p := ψ 0)).prod (analyticAt_fst (p := ψ 0))
    exact hswapAn.comp hψAnalytic
  have hψ0 : ψ 0 = u := by
    have hleft := Φ.toOpenPartialHomeomorph.left_inv
      Φ.pt_mem_toOpenPartialHomeomorph_source
    change Φ.toOpenPartialHomeomorph.symm (f u, 0) = u
    simpa [Φ, u] using hleft
  have hΓ0 : Γ 0 = (x, 0) := by
    simp [Γ, hψ0, swap, u]
  have hsecond : Γ =ᶠ[𝓝 0] fun t ↦ ((Γ t).1, t) := by
    have htend : Tendsto (fun t : ℂ ↦ (Φ.leftFun Φ.pt, t))
        (𝓝 (Φ.rightFun Φ.pt)) (𝓝 (Φ.prodFun Φ.pt)) := by
      rw [ImplicitFunctionData.prodFun_apply, nhds_prod_eq]
      exact tendsto_const_nhds.prodMk tendsto_id
    have hright := htend.eventually Φ.rightFun_implicitFunction
    have hright0 : ∀ᶠ t in 𝓝 (0 : ℂ),
        Φ.rightFun (Φ.implicitFunction (f u) t) = t := by
      simpa [Φ, u] using hright
    filter_upwards [hright0] with t ht
    have ht' : (ψ t).1 = t := by simpa [ψ, Φ, u] using ht
    simp [Γ, swap, ht']
  have hlocalInverse : ∀ᶠ z in 𝓝 a,
      (R.π z).1 = x ↔ Γ z.2 = z := by
    have hbase := Φ.leftFun_eq_iff_implicitFunction
    have hswapA : swap a = u := by simp [swap, a, u]
    have hswapTendsto : Tendsto swap (𝓝 a) (𝓝 u) := by
      have hs : Continuous swap := by fun_prop
      have ht : Tendsto swap (𝓝 a) (𝓝 (swap a)) := hs.continuousAt
      rw [hswapA] at ht
      exact ht
    have hpull := hswapTendsto.eventually hbase
    filter_upwards [hpull] with z hz
    have hz' : (R.π z).1 = x ↔ ψ z.2 = swap z := by
      simpa [Φ, f, u, swap, ψ, hfu] using hz
    constructor
    · intro h
      have := hz'.mp h
      simp [Γ, this, swap]
    · intro h
      apply hz'.mpr
      have hh := congrArg swap h
      simpa [Γ, swap] using hh
  have hψMap : Filter.map ψ (𝓝 0) =
      𝓝[f ⁻¹' {x}] u := by
    have hmap := Φ.map_implicitFunction_nhdsWithin_preimage (s := Set.univ)
    simpa [Φ, ψ, u, f, hfu] using hmap
  have hΓLevel : Filter.map Γ (𝓝 0) =
      𝓝[{z : AffinePoint | (R.π z).1 = x}] a := by
    calc
      Filter.map Γ (𝓝 0) = Filter.map swap (Filter.map ψ (𝓝 0)) := by
        simp only [Γ, Filter.map_map, Function.comp_def]
      _ = Filter.map swap (𝓝[f ⁻¹' {x}] u) := by rw [hψMap]
      _ = 𝓝[swap '' (f ⁻¹' {x})] (swap u) := by
        exact (Homeomorph.prodComm ℂ ℂ).isEmbedding.map_nhdsWithin_eq _ _
      _ = 𝓝[{z : AffinePoint | (R.π z).1 = x}] a := by
        congr 1
        · ext z
          constructor
          · rintro ⟨w, hw, rfl⟩
            simpa [f, swap] using hw
          · intro hz
            refine ⟨swap z, ?_, by simp [swap]⟩
            simpa [f, swap] using hz
  have hhornMem : R.horn ∈ 𝓝[{z : AffinePoint | (R.π z).1 = x}] a :=
    mem_nhdsWithin_of_mem_nhds (R.horn_open.mem_nhds haHorn)
  have hinter := nhdsWithin_inter_of_mem hhornMem
  have hset : R.horn ∩ {z : AffinePoint | (R.π z).1 = x} =
      {z | z ∈ R.horn ∧ R.π z = (x, 0)} := by
    ext z
    constructor
    · rintro ⟨hzHorn, hzFirst⟩
      refine ⟨hzHorn, Prod.ext hzFirst ?_⟩
      simpa using R.π_second_zero z hzHorn
    · rintro ⟨hzHorn, hz⟩
      exact ⟨hzHorn, congrArg Prod.fst hz⟩
  have hmapFibre : Filter.map Γ (𝓝 0) =
      𝓝[{z | z ∈ R.horn ∧ R.π z = (x, 0)}] (x, 0) := by
    rw [hΓLevel, ← hset, hinter]
  exact ⟨⟨Γ, hΓAnalytic, hΓ0, hsecond,
    by simpa [a] using hlocalInverse, by simpa [a] using hmapFibre⟩⟩

private theorem fixedLineFibre_reflection_eventually
    (D : FixedLineHornData) (R : HornRetraction D) (x : ℂ)
    (A : FixedLineFibreData D R x) :
    ∀ᶠ t : ℝ in 𝓝 0,
      A.Γ ((-t : ℝ) : ℂ) =
        affineReflectHorizontal (A.Γ (t : ℂ)) := by
  let fibre : Set AffinePoint :=
    {z | z ∈ R.horn ∧ R.π z = (x, 0)}
  have hΓmem : ∀ᶠ t : ℂ in 𝓝 0, A.Γ t ∈ fibre := by
    change fibre ∈ Filter.map A.Γ (𝓝 0)
    rw [A.map_fibre]
    exact self_mem_nhdsWithin
  have hΓmemReal : ∀ᶠ t : ℝ in 𝓝 0, A.Γ (t : ℂ) ∈ fibre :=
    Complex.continuous_ofReal.continuousAt.eventually hΓmem
  have hsecondReal : ∀ᶠ t : ℝ in 𝓝 0,
      A.Γ (t : ℂ) = ((A.Γ (t : ℂ)).1, (t : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.eventually A.second
  have hΓTendsto : Tendsto (fun t : ℝ => A.Γ (t : ℂ))
      (𝓝 0) (𝓝 (x, 0)) := by
    have h := A.analytic.continuousAt.tendsto.comp
      Complex.continuous_ofReal.continuousAt
    have h' : Tendsto (A.Γ ∘ Complex.ofReal) (𝓝 0) (𝓝 (x, 0)) := by
      simpa only [A.center] using h
    exact h'.congr' (Eventually.of_forall fun _ => rfl)
  have hreflectTendsto : Tendsto
      (fun t : ℝ => affineReflectHorizontal (A.Γ (t : ℂ)))
      (𝓝 0) (𝓝 (x, 0)) := by
    have h := affineReflectHorizontal_continuous.continuousAt.tendsto.comp
      hΓTendsto
    have h' : Tendsto
        (affineReflectHorizontal ∘ fun t : ℝ => A.Γ (t : ℂ))
        (𝓝 0) (𝓝 (x, 0)) := by
      simpa only [affineReflectHorizontal, neg_zero] using h
    exact h'.congr' (Eventually.of_forall fun _ => rfl)
  have hlocal := hreflectTendsto.eventually A.local_inverse
  filter_upwards [hΓmemReal, hsecondReal, hlocal] with t ht hs hloc
  let z := affineReflectHorizontal (A.Γ (t : ℂ))
  have hzHorn : z ∈ R.horn := R.horn_reflection ht.1
  have hzPi : R.π z = (x, 0) := by
    dsimp only [z]
    rw [R.π_reflection _ ht.1, ht.2]
    simp [affineReflectHorizontal]
  have hΓz : A.Γ z.2 = z := hloc.mp (congrArg Prod.fst hzPi)
  have hcoord : (A.Γ (t : ℂ)).2 = (t : ℂ) := by
    simpa using congrArg Prod.snd hs
  simpa [z, affineReflectHorizontal, hcoord] using hΓz

theorem _root_.P2M_Sol_42fcfc8edbde4d04b66e6c079508dcad.solution (D : FixedLineHornData) (R : HornRetraction D)
    (x : ℂ) (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner) :
    ∃ A : FixedLineFibreData D R x,
      ∀ᶠ t : ℝ in 𝓝 0, A.Γ ((-t : ℝ) : ℂ) =
        affineReflectHorizontal (A.Γ (t : ℂ)) := by
  obtain ⟨A⟩ := fixedLine_fibre_data D R x hxreal hxinner
  exact ⟨A, fixedLineFibre_reflection_eventually D R x A⟩

