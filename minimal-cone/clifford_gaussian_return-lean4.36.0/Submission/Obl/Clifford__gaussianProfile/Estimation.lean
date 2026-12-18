import Submission.Obl.Clifford__gaussianProfile.Growth

/-! # Displacement estimates with bounded slope and bounded velocity -/
open Set Filter Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordGraph
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity.Sheet
open Curvature

variable {f : Scalar} {R B M ε : ℝ}

theorem graph_vector {U : Profile} (hu : ContDiff ℝ ∞ U)
    (o : Point) (e : X) (c : ℝ) (p : Point) :
    grad (graph e U p) p.1 =
    vector (formatArg (state (o,e,c) U p)) := by
  ext j
  change fderiv ℝ (graph e U p) p.1 (axis j) =
    fderiv ℝ (cut U p.2) p.1 (axis j) + e j
  rw [graph_D hu,add_apply,project_axis]

theorem controls (hf : SmoothOdd f) (B : ℝ) :
    ∃ C N : ℝ, ∀ (R : ℝ) (o : Point) (e : X) (c : ℝ) U,
      Solves (model hf B) R (o,e,c) U → (∀ p ∈ box X R, ‖fderiv ℝ U p‖ ≤ B) →
        Control e R B C N U := by
  let q := model hf B
  let v := vector ∘ formatArg
  have hv : Continuous (fun x => dot (v x) (v x)) := by
    have hc : Continuous v := (vector_sm.comp fmt).continuous
    unfold dot
    fun_prop
  obtain ⟨D,hD⟩ := q.compact.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨A,hA⟩ := q.compact.exists_bound_of_continuousOn (f := q.g)
    (fun x hx => (q.sm x hx).2.continuousAt.continuousWithinAt)
  refine ⟨D+1,2*(D+1)*(A+B),fun R o e c U hsol hd => ?_⟩
  have hs (p) (hp : p ∈ box X R) : power (graph e U p) p.1 ≤ D := by
    rw [power_eq,graph_vector hsol.sm o e c]
    exact (le_abs_self _).trans (hD _ (hsol.mem hp))
  refine ⟨hd,fun p hp => by rw [add_sub_cancel_right]; exact hs p hp,fun p hp => ?_⟩
  let a := state (o,e,c) U p
  have he : metric (grad (graph e U p) p.1)
      (dd (graph e U p) p.1) = q.g a - dt U p := by
    rw [eq_sub_iff_add_eq,graph_vector hsol.sm o e c,graph_dd hsol.sm]
    exact hsol.pde p hp
  have ht : |dt U p| ≤ B := by
    simpa [dt,dir,Prod.norm_def,Real.norm_eq_abs] using
      (((fderiv ℝ U p).le_opNorm ((0,1):Point)).trans
        (mul_le_mul_of_nonneg_right (hd p hp) (norm_nonneg _)))
  have hb : |q.g a - dt U p| ≤ A+B :=
    (abs_sub _ _).trans (add_le_add (hA a (hsol.mem hp)) ht)
  have he' : denom (graph e U p) p.1 ≤ D+1 := by
    rw [denom,pair_eq,← power_eq,add_comm]
    exact add_le_add_left (hs p hp) _
  rw [minimal_eq,he,abs_mul,abs_of_pos (mul_pos zero_lt_two (denom_pos' ..))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left he' zero_le_two) hb (abs_nonneg _)
    (mul_nonneg zero_le_two ((denom_pos' ..).le.trans he'))

theorem estimates_first (hf : SmoothOdd f) (hB : 0 ≤ B) (hR : 0 < R) (hr : R ≤ 1)
    (e : X) (j : ℕ) : ∃ A : ℝ, ∀ (o : Point) (c : ℝ) U,
      Solves (model hf B) R (o,e,c) U → (∀ p ∈ box X R, ‖fderiv ℝ U p‖ ≤ B) →
        ∀ n ≤ j, ‖iteratedFDeriv ℝ n U 0‖ ≤ A := by
  obtain ⟨C,N,h⟩ := controls hf B
  obtain ⟨U,hL⟩ := growth (model hf B) hB e C N
  let S := {w : Params × Field X | Solves (model hf B) (R/2) w.1 w.2 ∧
    ∀ p ∈ box X (R/2), size w.2 p ≤ U/(R/2)}
  choose D hD using high (q := model hf B) (smooth hf) (t := fun w : S => w.val.1)
    (v := fun w => w.val.2) (fun i => i.property.1) (fun i => i.property.2) (half_pos hR)
  refine ⟨(Finset.range (j+1)).sup' Finset.nonempty_range_add_one D,
    fun o c V hs hd n hn => ?_⟩
  have hm := hL R hR hr _ _ hs (h R o e c V hs hd)
  have hi : ((o,e,c),V) ∈ S := by
    refine ⟨hs.mono (half_le_self hR.le),fun p hp => ?_⟩
    apply (le_div_iff₀' (half_pos hR)).mpr
    have hl : R/2 ≤ R - ‖p‖ := by linarith [(mem_box.mp hp).2]
    have hp' := mem_box.mpr ⟨(mem_box.mp hp).1,(mem_box.mp hp).2.trans (half_le_self hR.le)⟩
    exact (mul_le_mul_of_nonneg_right hl (size_nonneg _ _)).trans
      (hm p hp')
  exact (hD n ⟨_,hi⟩).trans (Finset.le_sup' D (Finset.mem_range.mpr (by omega)))

end Submission.Obl.Clifford__gaussianProfile.Regularity.Sheet
