import Submission.P2M.Context_c51065cc83ee4ff0a5ed3070f4e982c9
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Mathlib.Geometry.Manifold.Complex
import Submission.Theorems.Thm_Geometry_Equichordal_bounded_localHomeomorph_escaping_path_avoiding_countable
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_ramificationLocus_closed_discrete
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_eq_const_of_eventuallyEq
import Submission.Theorems.Thm_Geometry_Equichordal_complex_curve_closed_discrete_complement_preconnected
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
                                                             
                                        
                                                                                                 
                                                                                          
                                                                                      
                                                                                 
                                                                                              
                                         
                                            
                                           
                     

open Geometry.Equichordal Topology Filter Set
open scoped Manifold
set_option autoImplicit false

private theorem half_open_path_to_ray
    {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    (p : E → Y) (u : ℝ → E) {T : ℝ} (hT : 0 < T)
    (hu : ContinuousOn u (Ico 0 T)) (c : Y)
    (hc : Tendsto (fun t => p (u t)) (𝓝[Iio T] T) (𝓝 c))
    (hescape : ∀ x, ¬Tendsto u (𝓝[Iio T] T) (𝓝 x)) :
    ∃ F : ℝ → E, Continuous F ∧ Tendsto (fun t => p (F t)) atTop (𝓝 c) ∧
      ∀ x, ¬Tendsto F atTop (𝓝 x) := by
  let σ : ℝ → ℝ := fun t => T - T / (max t 0 + 2)
  have hden (t : ℝ) : 0 < max t 0 + 2 := by positivity
  have hσ (t : ℝ) : σ t ∈ Ico 0 T := by
    have hfrac : T / (max t 0 + 2) ≤ T := by
      apply (div_le_iff₀ (hden t)).mpr
      nlinarith [le_max_right t 0]
    exact ⟨sub_nonneg.mpr hfrac, sub_lt_self T (div_pos hT (hden t))⟩
  have hσcont : Continuous σ := by
    exact continuous_const.sub (continuous_const.div
      ((continuous_id.max continuous_const).add continuous_const) (fun t => (hden t).ne'))
  have hmaxtop : Tendsto (fun t : ℝ => max t 0 + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2
      (tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id)
  have hσlim : Tendsto σ atTop (𝓝[Iio T] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall (fun t => (hσ t).2)⟩
    have hdiv : Tendsto (fun t : ℝ => T / (max t 0 + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hmaxtop
    simpa only [σ, sub_zero] using tendsto_const_nhds.sub hdiv
  refine ⟨u ∘ σ, hu.comp_continuous hσcont hσ, hc.comp hσlim, ?_⟩
  intro x hx
  let τ : ℝ → ℝ := fun s => T / (T - s) - 2
  have hsub : Tendsto (fun s : ℝ => T - s) (𝓝[Iio T] T) (𝓝[Ioi 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [sub_self] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => T) (𝓝[Iio T] T) (𝓝 T)).sub
          (show Tendsto (fun s : ℝ => s) (𝓝[Iio T] T) (𝓝 T) from tendsto_id.mono_left nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (show s < T from hs)
  have hτtop : Tendsto τ (𝓝[Iio T] T) atTop := by
    have hdiv : Tendsto (fun s : ℝ => T / (T - s)) (𝓝[Iio T] T) atTop := by
      simpa only [div_eq_mul_inv, Function.comp_apply] using
        (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop hT
    simpa only [τ, sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-2) hdiv
  have hright : (u ∘ σ) ∘ τ =ᶠ[𝓝[Iio T] T] u := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show T / 2 < T by linarith))]
      with s hs hs2
    have hds : 0 < T - s := sub_pos.mpr hs
    have hτpos : 0 < τ s := by
      dsimp only [τ]
      apply sub_pos.mpr
      apply (lt_div_iff₀ hds).mpr
      have hs2' : T / 2 < s := hs2
      linarith
    have hid : σ (τ s) = s := by
      dsimp only [σ]
      rw [max_eq_left hτpos.le]
      dsimp only [τ]
      have hds0 : T - s ≠ 0 := hds.ne'
      field_simp [hT.ne', hds0]
      ring
    simp only [Function.comp_apply, hid]
  exact hescape x ((hx.comp hτtop).congr' hright)

theorem _root_.P2M_Sol_6f5c265cf5ba43838a0e60bc9ac51538.solution
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [Nonempty M] [PreconnectedSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M]
    (f : M → ℂ) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hbound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (hnonconstant : ¬ ∃ c : ℂ, ∀ x, f x = c)
    (A : Set ℂ) (hA : A.Countable) :
    ∃ c ∉ A, ∃ F : ℝ → M, Continuous F ∧
      Tendsto (fun t => f (F t)) atTop (𝓝 c) ∧
      ∀ x : M, ¬Tendsto F atTop (𝓝 x) := by
  classical
  have hnc : ∀ x, ¬∀ᶠ y in 𝓝 x, f y = f x := by
    intro x hx
    exact hnonconstant ⟨f x, mdifferentiable_eq_const_of_eventuallyEq f hf x (f x) hx⟩
  obtain ⟨hRclosed, hRdiscrete⟩ := mdifferentiable_ramificationLocus_closed_discrete f hf hnc
  have hRcount : (ramificationLocus f).Countable :=
    hRclosed.isLindelof.countable_of_isDiscrete hRdiscrete
  let B := f '' ramificationLocus f
  have hBcount : B.Countable := hRcount.image f
  let U := (ramificationLocus f)ᶜ
  have hUopen : IsOpen U := hRclosed.isOpen_compl
  have hUdense : Dense U :=
    (complex_curve_closed_discrete_complement_preconnected (ramificationLocus f)
      hRclosed hRdiscrete).1
  obtain ⟨x₀, hx₀⟩ := hUdense.nonempty
  let p : U → ℂ := fun x => f x.1
  have hpcont : Continuous p := hf.continuous.comp continuous_subtype_val
  have hfopen : IsOpenMap f := (mdifferentiable_isOpenMap_and_discrete_fibers f hf hnc).1
  have hpopen : IsOpenMap p := hfopen.comp hUopen.isOpenMap_subtype_val
  have hp : IsLocalHomeomorph p := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    have hxreg : ∃ V ∈ 𝓝 x.1, InjOn f V := by
      simpa only [U, mem_compl_iff, ramificationLocus, mem_ofPred_eq, not_not] using x.2
    obtain ⟨V, hVnhds, hVinj⟩ := hxreg
    obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.mp hVnhds
    let W' : Set U := Subtype.val ⁻¹' W
    have hW'open : IsOpen W' := hWo.preimage continuous_subtype_val
    have hxW' : x ∈ W' := hxW
    refine ⟨W', hW'open.mem_nhds hxW', ?_⟩
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨hpcont.comp continuous_subtype_val, ?_, hpopen.comp hW'open.isOpenMap_subtype_val⟩
    intro y z hyz
    apply Subtype.ext
    apply Subtype.ext
    exact hVinj (hWV y.2) (hWV z.2) hyz
  have hpbound : ∃ C : ℝ, ∀ x : U, ‖p x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound
    exact ⟨C, fun x => hC x.1⟩
  obtain ⟨c, T, u, hcAB, hT, hu, hu0, hlim, _, hescape⟩ :=
    bounded_localHomeomorph_escaping_path_avoiding_countable p hp hpbound
      ⟨x₀, hx₀⟩ (A ∪ B) (hA.union hBcount)
  have hcA : c ∉ A := fun hc => hcAB (Or.inl hc)
  have hcB : c ∉ B := fun hc => hcAB (Or.inr hc)
  let v : ℝ → M := fun t => (u t).1
  have hv : ContinuousOn v (Ico 0 T) := continuous_subtype_val.comp_continuousOn hu
  have hvescape : ∀ x, ¬Tendsto v (𝓝[Iio T] T) (𝓝 x) := by
    intro x hx
    have hfx : f x = c := tendsto_nhds_unique (hf.continuous.continuousAt.tendsto.comp hx) hlim
    have hxU : x ∈ U := by
      intro hxR
      exact hcB ⟨x, hxR, hfx⟩
    have hulim : Tendsto u (𝓝[Iio T] T) (𝓝 (⟨x, hxU⟩ : U)) :=
      (Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff).mpr hx
    exact hescape ⟨x, hxU⟩ hulim
  obtain ⟨F, hF, hFc, hFescape⟩ := half_open_path_to_ray f v hT hv c hlim hvescape
  exact ⟨c, hcA, F, hF, hFc, hFescape⟩

