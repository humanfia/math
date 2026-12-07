import Submission.P2M.Context_78fd3f5359604f02bf069d6087ddda31
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_constant_product_component_finite_cover
                                                                   
                                                      
                                             
                                  
                                               
                                                      
                                                                                                      

open Geometry.Equichordal Set Filter Topology Metric Function TopologicalSpace
open scoped Manifold ContDiff

private theorem connected_annulus (l u : ℝ) (hl : 0 < l) (hlu : l < u) :
    IsConnected {z : ℂ | l < ‖z‖ ∧ ‖z‖ < u} := by
  have hc := (isConnected_Ioo hlu).prod
    (isConnected_sphere (E := ℂ) (by simp [Complex.rank_real_complex]) 0
      (show (0 : ℝ) ≤ 1 by norm_num))
  have himg := hc.image (fun p : ℝ × ℂ => p.1 • p.2)
    (continuous_fst.smul continuous_snd).continuousOn
  convert himg using 1
  ext z
  constructor
  · intro hz
    have hn : 0 < ‖z‖ := hl.trans hz.1
    refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, ?_⟩, ?_⟩
    · simp only [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    · simp only [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
    have hvn : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hv
    change l < ‖t • v‖ ∧ ‖t • v‖ < u
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (hl.trans ht.1), hvn,
      mul_one, mem_Ioo] using ht

theorem _root_.P2M_Sol_55539feb87604cd0ba09d71a1291eeae.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 0)))
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (P y 0) = T.parameter (P x 0))
    (hprod : IsLocallyConstant (fun x => T.parameter (P x 0) * T.parameter (P x 1)))
    (A z : ℂ) (hz : z ≠ 0)
    (hfinite : {x | T.parameter (P x 0) * T.parameter (P x 1) = A ∧
      T.parameter (P x 0) = z}.Finite)
    (a b : ℝ) (ha : 0 < a) :
    IsCompact {x | T.parameter (P x 0) * T.parameter (P x 1) = A ∧
      a ≤ ‖T.parameter (P x 0)‖ ∧ ‖T.parameter (P x 0)‖ ≤ b} := by
  classical
  let s : X → ℂ := fun x => T.parameter (P x 0)
  let f : X → ℂ := fun x => T.parameter (P x 0) * T.parameter (P x 1)
  let l : ℝ := min a ‖z‖ / 2
  let u : ℝ := max b ‖z‖ + 1
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hl : 0 < l := by exact div_pos (lt_min ha hzpos) (by norm_num)
  have hla : l < a := by
    dsimp [l]
    have := min_le_left a ‖z‖
    linarith
  have hlz : l < ‖z‖ := by
    dsimp [l]
    have := min_le_right a ‖z‖
    linarith
  have hbu : b < u := by dsimp [u]; linarith [le_max_left b ‖z‖]
  have hzu : ‖z‖ < u := by dsimp [u]; linarith [le_max_right b ‖z‖]
  let U : Opens ℂ := ⟨{w | l < ‖w‖ ∧ ‖w‖ < u},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩
  have hUz : z ∈ U := ⟨hlz, hzu⟩
  have hUc : IsConnected (U : Set ℂ) := connected_annulus l u hl (hlz.trans hzu)
  let C : X → Set X := fun x => connectedComponentIn (s ⁻¹' U) x
  have hcomponent (x : X) (hx : s x ∈ U) :
      IsCompact (closure (C x)) ∧ ∃ y ∈ C x, s y = z ∧ f y = f x := by
    obtain ⟨V, hV, -, hVc, hVp, q, hq, -, -, -, hqsurj, -⟩ :=
      rawBoundaryTrajectory_constant_product_component_finite_cover cfg D T P hP hs hn
        hprod U hUc l u hl (fun w hw => hw.1.le) (fun w hw => hw.2.le) x hx
    have hVC : (V : Set X) = C x := hV
    obtain ⟨y, hy⟩ := hqsurj ⟨z, hUz⟩
    refine ⟨by rwa [hVC] at hVc, y, ?_, ?_, hVp y⟩
    · rw [← hVC]
      exact y.property
    · exact (hq y).symm.trans (congrArg Subtype.val hy)
  let F : Set X := {x | f x = A ∧ s x = z}
  have hFc : IsCompact (⋃ y ∈ F, closure (C y)) :=
    hfinite.isCompact_biUnion (fun y hy =>
      (hcomponent y (by change T.parameter (P y 0) ∈ U; rw [hy.2]; exact hUz)).1)
  have hf : Continuous f := hprod.continuous
  have hclosed : IsClosed {x | f x = A ∧ a ≤ ‖s x‖ ∧ ‖s x‖ ≤ b} :=
    (isClosed_eq hf continuous_const).inter
      ((isClosed_le continuous_const hs.continuous.norm).inter
        (isClosed_le hs.continuous.norm continuous_const))
  apply hFc.of_isClosed_subset hclosed
  intro x hx
  have hxU : s x ∈ U := ⟨hla.trans_le hx.2.1, hx.2.2.trans_lt hbu⟩
  obtain ⟨-, y, hyC, hyz, hyf⟩ := hcomponent x hxU
  have hyF : y ∈ F := ⟨hyf.trans hx.1, hyz⟩
  have hCC : C x = C y := connectedComponentIn_eq hyC
  refine mem_iUnion₂.mpr ⟨y, hyF, subset_closure ?_⟩
  rw [← hCC]
  exact mem_connectedComponentIn hxU

