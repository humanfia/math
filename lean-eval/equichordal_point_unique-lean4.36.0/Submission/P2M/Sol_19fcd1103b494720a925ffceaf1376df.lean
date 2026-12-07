import Submission.P2M.Context_b8327fb40b7c425584894351f5a84acd
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_projective_exhaustion
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordTrajectory_exhaustion
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
                                                           
                                                                         
                                                                     
                                                               
                                                                          
                                        
                            

open Geometry.Equichordal LeanEval.Geometry.Equichordal Metric Set

private theorem ofFn_trajectory (b : ℂ) (terminal : ℂ × ℂ) (n : ℕ)
    (p : Fin (n + 1) → ℂ × ℂ) :
    IsFiniteAffineTrajectory b terminal (List.ofFn p) ↔
      p (Fin.last n) = terminal ∧
        ∀ i : Fin n, CartesianAffineRelation b (p i.castSucc) (p i.succ) := by
  induction n with
  | zero => simp [List.ofFn_succ, IsFiniteAffineTrajectory]
  | succ n ih =>
      have he : List.ofFn p = p 0 :: List.ofFn (Fin.tail p) := List.ofFn_succ
      have he2 : List.ofFn (Fin.tail p) = p 1 :: List.ofFn (Fin.tail (Fin.tail p)) :=
        List.ofFn_succ
      have hsplit : IsFiniteAffineTrajectory b terminal (List.ofFn p) ↔
          CartesianAffineRelation b (p 0) (p 1) ∧
            IsFiniteAffineTrajectory b terminal (List.ofFn (Fin.tail p)) := by
        rw [he, he2]
        rfl
      rw [hsplit, ih]
      constructor
      · rintro ⟨hfirst, hlast, htail⟩
        refine ⟨hlast, ?_⟩
        intro i
        induction i using Fin.cases with
        | zero => exact hfirst
        | succ i => exact htail i
      · rintro ⟨hlast, hrel⟩
        exact ⟨hrel 0, hlast, fun i => hrel i.succ⟩

theorem _root_.P2M_Sol_19fcd1103b494720a925ffceaf1376df.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ < D.r) :
    let S : Set (CartesianProjectiveHistory (cfg.b : ℂ) n) :=
      {p | p.val (Fin.last n) = affineToCP2 (D.B.Φs ((D.B.μ : ℂ) ^ n * z))}
    (∃ e : (Fin n → Bool) ≃ S, ∀ w i,
      (e w).val.val i = affineToCP2
        (fanHistory (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w z i)) ∧
    S.Finite ∧ S.ncard = 2 ^ n := by
  classical
  dsimp only
  let b : ℂ := cfg.b
  let μ : ℝ := D.B.μ
  let φ := boundaryFanSeed D.B
  let terminal := D.B.Φs ((μ : ℂ) ^ n * z)
  let S : Set (CartesianProjectiveHistory b n) :=
    {p | p.val (Fin.last n) = affineToCP2 terminal}
  have hμ : 0 ≤ μ := D.B.μ_mem.1.le
  have hμ1 : μ ≤ 1 := D.B.μ_mem.2.le
  have hdom : ∀ w : List Bool, ∀ t : ℂ, ‖t‖ < D.r →
      fanWordCurve b μ φ w ((μ : ℂ) * t) ∈ fanPredecessorDomain b := by
    intro w t ht
    exact ((D.all_words w).2.2.2 false t ht).1
  have hscaled : ‖(μ : ℂ) ^ n * z‖ < D.r := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
    exact (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ hμ hμ1)).trans_lt hz
  have ht : semiProjectivePoint b (φ ((μ : ℂ) ^ n * z)).1
      (φ ((μ : ℂ) ^ n * z)).2 = terminal :=
    D.seed_phase _ (by simpa only [mem_ball, dist_zero_right] using hscaled)
  have hword (w : Fin n → Bool) :
      fanHistory b μ φ w z (Fin.last n) = terminal ∧
      ∀ i : Fin n, CartesianAffineRelation b
        (fanHistory b μ φ w z i.castSucc) (fanHistory b μ φ w z i.succ) := by
    apply (ofFn_trajectory b terminal n _).mp
    rw [(fanHistory_coordinates b μ φ n w z).1]
    have hh := (fanWordTrajectory_exhaustion b μ φ D.r hμ hμ1 hdom n z hz).1
      (List.ofFn w) List.length_ofFn
    rw [ht] at hh
    exact hh.2
  have hchart := cartesian_projective_affine_chart b
  let f : (Fin n → Bool) → S := fun w =>
    ⟨⟨fun i => affineToCP2 (fanHistory b μ φ w z i),
      fun i => (hchart.2.2 _ _).mpr ((hword w).2 i)⟩,
      congrArg affineToCP2 (hword w).1⟩
  have hexhaust (p : S) : ∃! w : Fin n → Bool, ∀ i,
      p.val.val i = affineToCP2 (fanHistory b μ φ w z i) := by
    apply fanHistory_projective_exhaustion b μ φ D.r hμ hμ1 hdom n z hz p.val
    rw [ht]
    exact p.property
  have hinj : Function.Injective f := by
    intro v w hvw
    obtain ⟨u, _, hu⟩ := hexhaust (f v)
    have hv : v = u := hu v (fun _ => rfl)
    have hw : w = u := hu w (fun i => congrArg (fun p : S => p.val.val i) hvw)
    exact hv.trans hw.symm
  have hsurj : Function.Surjective f := by
    intro p
    obtain ⟨w, hw, _⟩ := hexhaust p
    refine ⟨w, Subtype.ext (Subtype.ext (funext (fun i => (hw i).symm)))⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hc : S.ncard = 2 ^ n := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card]
    simp
  refine ⟨⟨e, fun _ _ => rfl⟩, ?_, hc⟩
  exact Set.finite_coe_iff.mp (Finite.of_equiv (Fin n → Bool) e)

