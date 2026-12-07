import Submission.P2M.Context_c2764ff092324d54bbbc2f3b028b3abb
import Submission.Theorems.Thm_Geometry_Equichordal_isPreconnected_of_dense_nonseparating_complement
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.DiscreteSubset
                                                                                         
                                             
                                                     
                                               
                                                      
                                     
                                      

open Topology Filter Metric Set

set_option autoImplicit false

private theorem punctured_complex_ball_preconnected (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball a r \ {a}) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall a r
  have hsource : e.source = univ := OpenPartialHomeomorph.univBall_source a r
  have htarget : e.target = ball a r := OpenPartialHomeomorph.univBall_target a hr
  have he0 : e 0 = a := OpenPartialHomeomorph.univBall_apply_zero a r
  have hp : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) (0 : ℂ)).isConnected.isPreconnected
  have himage : e '' ({0}ᶜ : Set ℂ) = ball a r \ {a} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨htarget ▸ e.map_source (hsource ▸ mem_univ w), ?_⟩
      intro heq
      have heq' : e w = e 0 := heq.trans he0.symm
      exact hw (e.injOn (hsource ▸ mem_univ w) (hsource ▸ mem_univ 0) heq')
    · rintro ⟨hz, hza⟩
      have hzt : z ∈ e.target := htarget.symm ▸ hz
      refine ⟨e.symm z, ?_, e.right_inv hzt⟩
      intro hw
      apply hza
      change e.symm z = 0 at hw
      change z = a
      rw [← e.right_inv hzt, hw, he0]
  rw [← himage]
  exact hp.image e (OpenPartialHomeomorph.continuous_univBall a r).continuousOn

theorem _root_.P2M_Sol_93a9b8f9471f4405893e93b74b1bea0a.solution {M : Type*} [TopologicalSpace M] [T1Space M]
    [ChartedSpace ℂ M] [PreconnectedSpace M] (B : Set M)
    (hBclosed : IsClosed B) (hB : IsDiscrete B) :
    Dense Bᶜ ∧ IsPreconnected Bᶜ := by
  have hdense : Dense Bᶜ := by
    apply dense_iff_inter_open.mpr
    intro U hU hUnonempty
    by_contra hnone
    have hUB : U ⊆ B := by
      intro x hx
      by_contra hxB
      exact hnone ⟨x, hx, hxB⟩
    obtain ⟨x, hx⟩ := hUnonempty
    obtain ⟨V, hVo, hVB⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hB x (hUB hx)
    have hVU : V ∩ U = {x} := by
      apply Subset.antisymm
      · exact fun y hy => hVB ▸ ⟨hy.1, hUB hy.2⟩
      · intro y hy
        have hxy : y = x := hy
        subst y
        have hxV : x ∈ V := (show x ∈ V ∩ B from hVB.symm ▸ mem_singleton x).1
        exact ⟨hxV, hx⟩
    have hxopen : IsOpen ({x} : Set M) := hVU ▸ hVo.inter hU
    let e := chartAt ℂ x
    have himage : e '' (e.source ∩ ({x} : Set M)) = {e x} := by
      ext z
      simp only [mem_image, mem_inter_iff, mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨_, rfl⟩, rfl⟩
        rfl
      · rintro rfl
        exact ⟨x, ⟨mem_chart_source ℂ x, rfl⟩, rfl⟩
    have hopen := e.isOpen_image_of_subset_source (e.open_source.inter hxopen)
      inter_subset_left
    rw [himage] at hopen
    exact not_isOpen_singleton (e x) hopen
  refine ⟨hdense, Geometry.Equichordal.isPreconnected_of_dense_nonseparating_complement
    Bᶜ hdense ?_⟩
  intro x hx
  have hxB : x ∈ B := by simpa only [mem_compl_iff, not_not] using hx
  let e := chartAt ℂ x
  let V : Set M := e.source ∩ (B \ {x})ᶜ
  have hVopen : IsOpen V := e.open_source.inter (isClosed_of_subset_discrete_closed sdiff_subset hB hBclosed).isOpen_compl
  have hxV : x ∈ V := ⟨mem_chart_source ℂ x, fun h => h.2 rfl⟩
  have himageopen : IsOpen (e '' V) := e.isOpen_image_of_subset_source hVopen inter_subset_left
  have hximage : e x ∈ e '' V := ⟨x, hxV, rfl⟩
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (himageopen.mem_nhds hximage)
  have hrt : ball (e x) r ⊆ e.target := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hrV hz
    exact e.map_source hy.1
  let U : Set M := e.source ∩ e ⁻¹' ball (e x) r
  have hUopen : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have hxU : x ∈ U := ⟨mem_chart_source ℂ x, Set.mem_preimage.mpr (mem_ball_self hr)⟩
  refine ⟨U, hUopen.mem_nhds hxU, ?_⟩
  have himage : e.symm '' (ball (e x) r \ {e x}) = U ∩ Bᶜ := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hzne⟩, rfl⟩
      have hzt := hrt hz
      have hyV : e.symm z ∈ V := by
        obtain ⟨w, hwV, hwz⟩ := hrV hz
        rw [← hwz, e.left_inv hwV.1]
        exact hwV
      refine ⟨⟨e.map_target hzt, ?_⟩, ?_⟩
      · change e (e.symm z) ∈ ball (e x) r
        simpa only [e.right_inv hzt] using hz
      · intro hyB
        apply hyV.2
        refine ⟨hyB, ?_⟩
        intro hyx
        apply hzne
        change z = e x
        rw [← e.right_inv hzt, hyx]
    · rintro ⟨⟨hys, hyr⟩, hyB⟩
      refine ⟨e y, ⟨hyr, ?_⟩, e.left_inv hys⟩
      intro heq
      exact hyB ((e.injOn hys (mem_chart_source ℂ x) heq) ▸ hxB)
  rw [← himage]
  exact (punctured_complex_ball_preconnected (e x) hr).image e.symm
    (e.symm.continuousOn.mono (fun z hz => hrt hz.1))

