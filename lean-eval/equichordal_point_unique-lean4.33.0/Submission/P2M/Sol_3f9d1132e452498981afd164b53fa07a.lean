import Submission.P2M.Context_d5f29299dded4f2d8de38b9e1518e590
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_homeomorph_of_invariant
import Submission.Theorems.Thm_Geometry_Equichordal_tdyn_ambient_fixed_iff
                                                         
                                                              
                                                                             
                                                               

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

theorem _root_.P2M_Sol_3f9d1132e452498981afd164b53fa07a.solution (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    ∃ T : frontier cfg.K ≃ₜ frontier cfg.K,
      (∀ X : frontier cfg.K, (T X : Plane) = tdynFormula cfg.b X) ∧
      ∀ X : frontier cfg.K,
        T X = X ↔ (X : Plane) = E.left ∨ (X : Plane) = E.right := by
  have hR (X : Plane) (hX : X ∈ frontier cfg.K) :=
    endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right hX
  have hL (X : Plane) (hX : X ∈ frontier cfg.K) :=
    endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_left hX
  obtain ⟨R, hRval⟩ := endpointFlip_homeomorph_of_invariant
    (fun X hX => (hR X hX).1) (fun X hX => (hR X hX).2)
  obtain ⟨L, hLval⟩ := endpointFlip_homeomorph_of_invariant
    (fun X hX => (hL X hX).1) (fun X hX => (hL X hX).2)
  let T := R.trans L
  have hTval (X : frontier cfg.K) : (T X : Plane) = tdynFormula cfg.b X := by
    change (L (R X) : Plane) = _
    rw [hLval, hRval]
    rfl
  have hb : cfg.b ∈ Ioo (0 : ℝ) (1/2) := ⟨cfg.b_pos, cfg.b_lt_half⟩
  have hc := abs_lt.mp E.center_bound
  have hfixL : tdynFormula cfg.b E.left = E.left := by
    apply (tdyn_ambient_fixed_iff hb E.left_in_dynDomain).mpr
    refine ⟨E.center - 1/2, E.left_eq, Or.inl ?_⟩
    constructor <;> linarith [hc.1, hc.2]
  have hfixR : tdynFormula cfg.b E.right = E.right := by
    apply (tdyn_ambient_fixed_iff hb E.right_in_dynDomain).mpr
    refine ⟨E.center + 1/2, E.right_eq, Or.inr ?_⟩
    constructor <;> linarith [hc.1, hc.2]
  refine ⟨T, hTval, ?_⟩
  intro X
  constructor
  · intro hfix
    have hfix' : tdynFormula cfg.b (X : Plane) = X := by
      rw [← hTval, hfix]
    have hXdomain : (X : Plane) ∈ dynDomain cfg.b :=
      ⟨(hR X X.property).1, (hL _ (hR X X.property).2).1⟩
    obtain ⟨x, hx, _⟩ := (tdyn_ambient_fixed_iff hb hXdomain).mp hfix'
    have hmem : (X : Plane) ∈ frontier cfg.K ∩ {p | p 1 = 0} := by
      refine ⟨X.property, ?_⟩
      change (X : Plane) 1 = 0
      rw [hx]
      simp [axisPoint]
    rw [E.frontier_axis] at hmem
    simpa only [mem_insert_iff, mem_singleton_iff] using hmem
  · rintro (hX | hX)
    · apply Subtype.ext
      rw [hTval, hX, hfixL]
    · apply Subtype.ext
      rw [hTval, hX, hfixR]

