import Submission.P2M.Context_795039cc52ef404f9bdb4f17d4f648c5
import Submission.Theorems.Thm_Geometry_Equichordal_exists_symmetric_fixed_line_fibre
import Submission.Theorems.Thm_Geometry_Equichordal_boundary_eventually_pi_eq
import Submission.Theorems.Thm_Geometry_Equichordal_exists_circle_local_param
import Submission.Theorems.Thm_Geometry_Equichordal_map_nhds_eq_of_continuous_locally_injective_real
                                                                          
                                                                  
                                                                  
                                                                                         

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set

private def xCoord (p : Plane) : ℝ := p 0
private def yCoord (p : Plane) : ℝ := p 1

@[simp] private theorem affineReflectHorizontal_involutive
    (z : AffinePoint) :
    affineReflectHorizontal (affineReflectHorizontal z) = z := by
  simp [affineReflectHorizontal]

private theorem affineReflectHorizontal_continuous :
    Continuous affineReflectHorizontal := by
  unfold affineReflectHorizontal
  fun_prop

private theorem complexifyPoint_reflectHorizontal (p : Plane) :
    complexifyPoint (reflectHorizontal p) =
      affineReflectHorizontal (complexifyPoint p) := by
  apply Prod.ext
  · simp [complexifyPoint, reflectHorizontal]
    rfl
  · simp [complexifyPoint, reflectHorizontal]
    rfl

private noncomputable def realifyPointCLM : AffinePoint →L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      Fin.cases
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
        (fun _ => Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) i)

private theorem realifyPointCLM_apply (z : AffinePoint) :
    realifyPointCLM z = realifyPoint z := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i
  · simp [realifyPointCLM, realifyPoint]
  · change z.2.re = z.2.re
    rfl

private theorem realifyPoint_complexifyPoint (p : Plane) :
    realifyPoint (complexifyPoint p) = p := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [realifyPoint, complexifyPoint]

private theorem yCoord_realifyPoint (z : AffinePoint) :
    yCoord (realifyPoint z) = z.2.re := by
  simp [yCoord, realifyPoint]

private theorem realifyPoint_analytic :
    AnalyticOnNhd ℝ realifyPoint Set.univ := by
  intro z hz
  have heq : (realifyPointCLM : AffinePoint → Plane) = realifyPoint :=
    funext realifyPointCLM_apply
  rw [← heq]
  exact realifyPointCLM.analyticAt z

private noncomputable def complexifyPointCLM : Plane →L[ℝ] AffinePoint :=
  (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)).prod
    (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap))

private theorem complexifyPointCLM_apply (p : Plane) :
    complexifyPointCLM p = complexifyPoint p := by
  ext <;> simp [complexifyPointCLM, complexifyPoint]

private theorem complexifyPoint_analytic :
    AnalyticOnNhd ℝ complexifyPoint Set.univ := by
  intro p hp
  have heq : (complexifyPointCLM : Plane → AffinePoint) = complexifyPoint :=
    funext complexifyPointCLM_apply
  rw [← heq]
  exact complexifyPointCLM.analyticAt p

private structure BoundaryCircleParam (C : Set Plane) (p : Plane) where
  q : ℝ → Plane
  continuous : Continuous q
  center : q 0 = p
  map_nhds : Filter.map q (𝓝 0) = 𝓝[C] p
  locally_injective : ∃ U ∈ 𝓝 (0 : ℝ), Set.InjOn q U

private theorem boundary_circle_param (C : Set Plane) (p : Plane)
    (hp : p ∈ C) (hcircle : Nonempty (C ≃ₜ Circle)) :
    Nonempty (BoundaryCircleParam C p) := by
  obtain ⟨q, hc, h0, hm, hi⟩ := exists_circle_local_param C p hp hcircle
  exact ⟨⟨q, hc, h0, hm, hi⟩⟩

theorem _root_.P2M_Sol_e18c9cffc2cf4a24bb0b070428f0ecdb.solution
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (hclosed : IsClosed C)
    (hcircle : Nonempty (C ≃ₜ Circle))
    (p : Plane) (x : ℂ) (hp : p ∈ C)
    (hpaxis : complexifyPoint p = (x,0))
    (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner)
    (hrealInvariant : ∀ q ∈ C, complexifyPoint q ∈ R.horn →
      ∃ q' ∈ C, D.T (complexifyPoint q) = complexifyPoint q' ∧
        complexifyPoint q' ∈ R.horn)
    (haxisUnique : C ∩ complexifyPoint ⁻¹'
      (R.horn ∩ ({z | z.2 = 0} : Set AffinePoint)) = {p}) :
    StrongBoundaryGermAt D R C p x := by
  obtain ⟨A, hAReflection⟩ := exists_symmetric_fixed_line_fibre D R x hxreal hxinner
  let Q : BoundaryCircleParam C p :=
    Classical.choice (boundary_circle_param C p hp hcircle)
  let yCLM : Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hyCLM (q : Plane) : yCLM q = yCoord q := by
    simp [yCLM, yCoord]
  let η : ℝ → ℝ := fun s ↦ yCoord (Q.q s)
  have hηCont : Continuous η := by
    have heq : (yCLM : Plane → ℝ) = yCoord := funext hyCLM
    change Continuous (yCoord ∘ Q.q)
    rw [← heq]
    exact yCLM.continuous.comp Q.continuous
  have hQComplexTendsto : Tendsto (fun s ↦ complexifyPoint (Q.q s))
      (nhds 0) (nhds (x, 0)) := by
    have hcomp : Continuous (fun s ↦ complexifyPoint (Q.q s)) := by
      have heq : (complexifyPointCLM : Plane → AffinePoint) =
          complexifyPoint := funext complexifyPointCLM_apply
      rw [← heq]
      exact complexifyPointCLM.continuous.comp Q.continuous
    have ht : Tendsto (fun s ↦ complexifyPoint (Q.q s))
        (nhds (0 : ℝ)) (nhds (complexifyPoint (Q.q 0))) :=
      hcomp.continuousAt
    simpa only [Q.center, hpaxis] using ht
  have hpi := boundary_eventually_pi_eq D R C hclosed p x hpaxis
    hxreal hxinner hrealInvariant haxisUnique
  rw [← Q.map_nhds, Filter.eventually_map] at hpi
  have hlocal := hQComplexTendsto.eventually A.local_inverse
  have hΓηQ : ∀ᶠ s in nhds (0 : ℝ),
      A.Γ (η s : ℂ) = complexifyPoint (Q.q s) := by
    filter_upwards [hpi, hlocal] with s hs hloc
    apply hloc.mp
    simpa using congrArg Prod.fst hs
  have hη0 : η 0 = 0 := by
    have hy : (yCoord p : ℂ) = 0 := congrArg Prod.snd hpaxis
    have hyr : yCoord p = 0 := Complex.ofReal_injective hy
    simp [η, Q.center, hyr]
  have hηLocalInjective : ∃ U ∈ nhds (0 : ℝ), Set.InjOn η U := by
    obtain ⟨U, hU, hUinj⟩ := Q.locally_injective
    let V : Set ℝ := {s | A.Γ (η s : ℂ) = complexifyPoint (Q.q s)}
    have hV : V ∈ nhds (0 : ℝ) := hΓηQ
    refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
    intro s hs t ht hst
    apply hUinj hs.1 ht.1
    have hc : complexifyPoint (Q.q s) = complexifyPoint (Q.q t) := by
      rw [← hs.2, ← ht.2, hst]
    calc
      Q.q s = realifyPoint (complexifyPoint (Q.q s)) :=
        (realifyPoint_complexifyPoint _).symm
      _ = realifyPoint (complexifyPoint (Q.q t)) :=
        congrArg realifyPoint hc
      _ = Q.q t := realifyPoint_complexifyPoint _
  have hηMap : Filter.map η (nhds 0) = nhds 0 := by
    rw [map_nhds_eq_of_continuous_locally_injective_real hηCont hηLocalInjective, hη0]
  let γ : ℝ → Plane := fun t ↦ realifyPoint (A.Γ (t : ℂ))
  have hγAnalytic : AnalyticAt ℝ γ 0 := by
    have hΓReal : AnalyticAt ℝ A.Γ (0 : ℂ) := A.analytic.restrictScalars
    have hOfReal : AnalyticAt ℝ (Complex.ofRealCLM : ℝ → ℂ) 0 :=
      Complex.ofRealCLM.analyticAt 0
    have hcomp : AnalyticAt ℝ
        (A.Γ ∘ (Complex.ofRealCLM : ℝ → ℂ)) 0 :=
      hΓReal.comp_of_eq hOfReal (by simp)
    have hreal : AnalyticAt ℝ realifyPoint (A.Γ 0) := by
      rw [← funext realifyPointCLM_apply]
      exact realifyPointCLM.analyticAt _
    have hall := hreal.comp_of_eq hcomp (by simp)
    simpa [γ, Function.comp_def] using hall
  have hγ0 : γ 0 = p := by
    dsimp [γ]
    rw [A.center, ← hpaxis, realifyPoint_complexifyPoint]
  have hγηQ : ∀ᶠ s in nhds (0 : ℝ), γ (η s) = Q.q s := by
    filter_upwards [hΓηQ] with s hs
    dsimp [γ]
    rw [hs, realifyPoint_complexifyPoint]
  have hγMap : Filter.map γ (nhds 0) = nhdsWithin p C := by
    calc
      Filter.map γ (nhds 0) = Filter.map γ (Filter.map η (nhds 0)) := by
        rw [hηMap]
      _ = Filter.map (γ ∘ η) (nhds 0) := by rw [Filter.map_map]
      _ = Filter.map Q.q (nhds 0) := Filter.map_congr hγηQ
      _ = nhdsWithin p C := Q.map_nhds
  have hcompatEta : ∀ᶠ (s : ℝ) in nhds (0 : ℝ),
      A.Γ (η s : ℂ) = complexifyPoint (γ (η s)) := by
    filter_upwards [hΓηQ, hγηQ] with s hs hq
    rw [hs, hq]
  have hcompat : ∀ᶠ (t : ℝ) in nhds (0 : ℝ),
      A.Γ (t : ℂ) = complexifyPoint (γ t) := by
    rw [← hηMap, Filter.eventually_map]
    exact hcompatEta
  have hnegTendsto : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    have hAt :=
      (continuous_neg : Continuous (fun t : ℝ => -t)).continuousAt
        (x := (0 : ℝ))
    change Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) at hAt
    simpa only [neg_zero] using hAt
  have hcompatNeg : ∀ᶠ (t : ℝ) in nhds (0 : ℝ),
      A.Γ ((-t : ℝ) : ℂ) = complexifyPoint (γ (-t)) :=
    hnegTendsto.eventually hcompat
  have hΓReflection := hAReflection
  have hγReflection : ∀ᶠ t : ℝ in nhds 0,
      reflectHorizontal (γ t) = γ (-t) := by
    filter_upwards [hcompat, hcompatNeg, hΓReflection] with t ht htneg hreflect
    have hc : complexifyPoint (reflectHorizontal (γ t)) =
        complexifyPoint (γ (-t)) := by
      rw [complexifyPoint_reflectHorizontal, ← ht, ← htneg]
      exact hreflect.symm
    calc
      reflectHorizontal (γ t) =
          realifyPoint (complexifyPoint (reflectHorizontal (γ t))) :=
        (realifyPoint_complexifyPoint _).symm
      _ = realifyPoint (complexifyPoint (γ (-t))) :=
        congrArg realifyPoint hc
      _ = γ (-t) := realifyPoint_complexifyPoint _
  have hγmem : ∀ᶠ t : ℝ in nhds 0, γ t ∈ C := by
    change C ∈ Filter.map γ (nhds 0)
    rw [hγMap]
    exact self_mem_nhdsWithin
  have hγmemNeg : ∀ᶠ t : ℝ in nhds 0, γ (-t) ∈ C :=
    hnegTendsto.eventually hγmem
  have hlocalReflection : ∀ᶠ q in 𝓝[C] p,
      reflectHorizontal q ∈ C := by
    rw [← hγMap, Filter.eventually_map]
    filter_upwards [hγReflection, hγmemNeg] with t ht htC
    rwa [ht]
  obtain ⟨εc, hεc, hΓAnalytic⟩ := A.analytic.exists_ball_analyticOnNhd
  have hcompatSet : {t : ℝ |
      A.Γ (t : ℂ) = complexifyPoint (γ t)} ∈ nhds (0 : ℝ) := hcompat
  rw [Metric.mem_nhds_iff] at hcompatSet
  obtain ⟨εr, hεr, hεrSub⟩ := hcompatSet
  let ε : ℝ := min εc εr
  have hε : 0 < ε := lt_min hεc hεr
  have hgerm : StrongBoundaryGermAt D R C p x := by
    refine ⟨ε, hε, γ, A.Γ, hγAnalytic, hγ0, ?_, A.center,
      hγMap, ?_, A.map_fibre, hlocalReflection⟩
    · exact hΓAnalytic.mono (Metric.ball_subset_ball (min_le_left _ _))
    · intro t ht
      apply hεrSub
      rw [Metric.mem_ball, dist_zero_right,
        Complex.norm_real] at ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact ht.trans_le (min_le_right _ _)
  exact hgerm


