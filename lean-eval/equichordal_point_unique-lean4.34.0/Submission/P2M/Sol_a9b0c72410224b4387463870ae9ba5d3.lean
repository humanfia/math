import Submission.P2M.Context_97e6b885f0014d609c8796aaf990a9c6
import Submission.Theorems.Thm_Geometry_Equichordal_cartesianProjectiveHistory_uniform_axial_control
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_activity_tail_uniform_collapse
import Submission.Theorems.Thm_Geometry_Equichordal_fanMajorant_uniform_local_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fan_half_integer_center_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_centers_reflected_separation
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Tactic
                                                                                         
                                                                                       
                                                                         
                                                                       
                                                                             
                                                                          
                     

open Geometry.Equichordal Metric Set Filter Topology

private theorem reflected_center (k : ℤ) : fanHalfCenter (1 - k) = -fanHalfCenter k := by
  simp [fanHalfCenter]
  push_cast
  ring

private theorem axial_index_unique (x : ℂ) (i j : ℤ)
    (hi : ‖x - fanHalfCenter i‖ < 1 / 4)
    (hj : ‖x - fanHalfCenter j‖ < 1 / 4) : i = j := by
  have hcenters : fanHalfCenter i - fanHalfCenter j = ((i-j : ℤ) : ℂ) := by
    simp [fanHalfCenter]
  have hnorm : ‖((i-j : ℤ) : ℂ)‖ < 1 := by
    rw [← hcenters]
    have ht := norm_sub_le_norm_sub_add_norm_sub (fanHalfCenter i) x (fanHalfCenter j)
    rw [norm_sub_rev (fanHalfCenter i) x] at ht
    linarith
  have habs : |i-j| < (1 : ℤ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs] at hnorm
    exact_mod_cast hnorm
  have h₁ := le_abs_self (i-j)
  have h₂ := neg_le_abs (i-j)
  omega

theorem _root_.P2M_Sol_a9b0c72410224b4387463870ae9ba5d3.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    let Φ := fun (w : List Bool) (z : ℂ) =>
      semiProjectivePoint (cfg.b : ℂ) (Ψ w z).1 (Ψ w z).2
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧ ∀ N : ℕ, ∃ K : ℕ,
      ∀ (u v : List Bool) (z t : ℂ) (H : CartesianProjectiveHistory (cfg.b : ℂ) N),
        ‖z‖ ≤ r → ‖t‖ ≤ r →
        H.val 0 = affineToCP2 (-Φ u z) →
        H.val (Fin.last N) = affineToCP2 (Φ v t) →
        (fanWordActiveTrace u).length < K ∧ (fanWordActiveTrace v).length < K := by
  classical
  dsimp only
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
  let Φ := fun (w : List Bool) (z : ℂ) =>
    semiProjectivePoint (cfg.b : ℂ) (Ψ w z).1 (Ψ w z).2
  let a := fun w : List Bool => fanWordIndex 0 w
  obtain ⟨r₀, hr₀, hr₀R, hr₀D, htail⟩ := boundaryFanData_activity_tail_uniform_collapse cfg D R hR
  obtain ⟨r₁, hr₁, hr₁D, hsmall⟩ :=
    (fanMajorant_uniform_local_bounds D.P D.Q D.A D.r D.P_pos.le D.Q_pos.le
      D.A_pos.le D.r_pos D.small).2 (1/4) (by norm_num)
  let r := min r₀ r₁ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrr₀ : r < r₀ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_left _ _)
  have hrr₁ : r < r₁ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_right _ _)
  have hgap : ∀ k : ℤ, 1/2 - cfg.b ≤ ‖fanHalfCenter k - (cfg.b : ℂ)‖ ∧
      1/2 - cfg.b ≤ ‖fanHalfCenter k + (cfg.b : ℂ)‖ := by
    intro k
    have h := fan_half_integer_center_bounds cfg.b cfg.b_pos cfg.b_lt_half k
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  have hemb := (cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective
  have hx : ∀ w : List Bool, ∀ z : ℂ, ‖z‖ ≤ r →
      ‖(Φ w z).1 - fanHalfCenter (a w)‖ < 1/4 := by
    intro w z hz
    have hs := hsmall (a w) (Ψ w) (D.all_words w).2.1 z
      (show z ∈ ball (0 : ℂ) r₁ by simpa using hz.trans_lt hrr₁)
    exact lt_of_le_of_lt (norm_fst_le (Ψ w z - (fanHalfCenter (a w), 0))) hs
  have hxneg : ∀ w : List Bool, ∀ z : ℂ, ‖z‖ ≤ r →
      ‖(-Φ w z).1 - fanHalfCenter (1 - a w)‖ < 1/4 := by
    intro w z hz
    rw [reflected_center]
    simpa only [Prod.fst_neg, neg_sub_neg, norm_sub_rev] using hx w z hz
  have heven : ∀ w : List Bool, Even (a w) := fanWord_centers_reflected_separation.1
  refine ⟨r, hr, hrr₀.trans hr₀R, hrr₀.trans hr₀D, ?_⟩
  intro N
  obtain ⟨δ, hδ, hhistory⟩ := cartesianProjectiveHistory_uniform_axial_control
    (cfg.b : ℂ) (1/2 - cfg.b) (by linarith [cfg.b_lt_half]) hgap N (1/4) (by norm_num)
  obtain ⟨K, hK⟩ := htail δ hδ
  refine ⟨K, ?_⟩
  intro u v z t H hz ht hstart hend
  constructor
  · by_contra hu
    have hcollapse : ‖-Φ u z - (fanHalfCenter (1-a u), 0)‖ < δ := by
      have hh := (hK u (by omega) z (hz.trans_lt hrr₀)).2
      rw [reflected_center]
      rw [show -Φ u z - (-fanHalfCenter (a u), 0) =
        -(Φ u z - (fanHalfCenter (a u), 0)) by ext <;> simp <;> ring, norm_neg]
      exact hh
    obtain ⟨j, q, hq, hj, hnear⟩ :=
      hhistory H (1-a u) (-Φ u z) (Or.inl hstart) hcollapse (Fin.last N)
    have hqeq : q = Φ v t := hemb (hq.symm.trans hend)
    subst q
    have hj_eq : j = a v := axial_index_unique (Φ v t).1 j (a v)
      (lt_of_le_of_lt (norm_fst_le (Φ v t - (fanHalfCenter j, 0))) hnear) (hx v t ht)
    rcases heven u with ⟨m, hm⟩
    rcases heven v with ⟨n, hn⟩
    rcases hj with ⟨l, hl⟩
    omega
  · by_contra hv
    have hcollapse := (hK v (by omega) t (ht.trans_lt hrr₀)).2
    obtain ⟨j, q, hq, hj, hnear⟩ :=
      hhistory H (a v) (Φ v t) (Or.inr hend) hcollapse 0
    have hqeq : q = -Φ u z := hemb (hq.symm.trans hstart)
    subst q
    have hj_eq : j = 1-a u := axial_index_unique (-Φ u z).1 j (1-a u)
      (lt_of_le_of_lt (norm_fst_le (-Φ u z - (fanHalfCenter j, 0))) hnear) (hxneg u z hz)
    rcases heven u with ⟨m, hm⟩
    rcases heven v with ⟨n, hn⟩
    rcases hj with ⟨l, hl⟩
    omega

