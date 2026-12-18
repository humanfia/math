import Submission.Obl.Clifford__gaussianProfile.Offset
import Submission.Obl.Clifford__localGraphStep.Ball

/-! # Uniform derivatives in the physical squared coordinates -/

open Set Filter Metric
open CliffordGaussianReturn hiding chart
open scoped Topology ContDiff
open Submission.Lib.CliffordGraph Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi hiding section_compact
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordDisplacement (Chart shift cylinder)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Orbit
open Submission.Obl.Clifford__localGraphStep (section_ne section_compact)

theorem sum_uj {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {u v : I → E → F}
    (h : UJ {0} n u) (h' : UJ {0} n v) : UJ {0} n (fun i x => u i x + v i x) :=
  (h.pair h').linear (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem translate_uj {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u : I → E → ℝ} {p : I → E} (hu : ∀ i, ContDiff ℝ ∞ (u i))
    {T : ℝ} (hb : ∀ i j, j ≤ n → ‖iteratedFDeriv ℝ j (u i) (p i)‖ ≤ T) :
    UJ {0} n (fun i x => u i (p i+x)) := by
  refine ⟨fun i x _ => (hu i).contDiffAt.comp x (contDiffAt_const.add contDiffAt_id),
    fun j hj => ⟨max T 0,le_max_right _ _,?_⟩⟩
  rintro i x (rfl : x = 0)
  rw [iteratedFDeriv_comp_add_left,add_zero]
  simpa using (hb i j hj).trans (le_max_left T 0)

structure Datum (k : ℕ) (B R A : ℝ) where
  g : Scalar
  hg : SmoothOdd g
  z : Base
  hz : z ∈ domain g
  hb : ∀ j : ℕ, j ≤ 1 → ‖iteratedFDeriv ℝ j g z‖ ≤ B
  i : X
  U : Profile
  hc : Oblique g z R i U
  ha : ∀ n : ℕ, n ≤ 2*k → ‖iteratedFDeriv ℝ n U (chart g z)‖ ≤ A

namespace Datum

variable {k : ℕ} {B R A : ℝ}
local notation "D" => Datum k B R A
def origin (d : D) := chart d.g d.z

theorem mem (d : D) : d.origin ∈ Submission.Lib.CliffordGauge.unitSection :=
  ⟨chart_nonneg d.hz,chart_mass d.hz⟩

theorem low_uj : UJ {0} 1 (fun d : D => fun x => d.g (d.z+x)) :=
  translate_uj (u := fun d : D => d.g) (p := fun d => d.z)
    (fun d => d.hg.1) (T := B) fun d j hj => d.hb j (by omega)

theorem ambient_uj : UJ {0} 1 (fun d : D => fun p => profile d.g (d.origin + p)) := by
  have hp : UJ {0} 1 (fun d : D => fun p : Point => d.origin + p) :=
    sum_uj (UJ.param _ 1 section_compact mem) (UJ.fixed D 1 isCompact_singleton
      (p := id) (fun _ _ => contDiffAt_id))
  have hs (d : D) : MapsTo (fun p => d.origin + p) {0} Submission.Lib.CliffordGauge.unitSection := by
    rintro p (rfl : p = 0)
    simpa using d.mem
  have hr := UJ.comp hp (UJ.fixed D 1 section_compact (p := rad)
    (fun _ h => rad_smooth (section_ne h))) hs
  have hl := UJ.comp hp (UJ.fixed D 1 section_compact (p := fun p => L p.1 / rad p)
    (fun p h => ContDiffAt.div (by unfold L Submission.Lib.CliffordGraph.A Submission.Lib.CliffordGraph.B; fun_prop)
      (rad_smooth (section_ne h)) (rad_pos (section_ne h)).ne')) hs
  have hq := UJ.comp hp (UJ.fixed D 1 section_compact (p := coord)
    (fun _ h => coord_smooth (section_ne h))) hs
  have hq₀ : UJ {0} 1 (fun d : D => fun _ : Point => d.z) :=
    UJ.param _ 1 (section_compact.image_of_continuousOn
      (show ContinuousOn coord _ from fun _ h =>
        (coord_smooth (section_ne h)).continuousAt.continuousWithinAt))
      (fun d => ⟨d.origin,d.mem,chart_coord d.hz⟩)
  have hg := UJ.comp (hq.sub hq₀) (low_uj (k := k) (B := B) (R := R) (A := A))
    (by rintro d p (rfl : p = 0); simp [origin,chart_coord d.hz])
  apply (sum_uj hl (UJ.mul hr hg)).congr
  intro d _ _
  filter_upwards with p
  simp [profile,vary]

theorem axis_bound :
    ∃ C : ℝ, ∀ d : D, |dir (d.i,0) (profile d.g) d.origin| ≤ C := by
  obtain ⟨C,_,hC⟩ := UJ.bound (ambient_uj (k := k) (B := B) (R := R) (A := A)) 1 le_rfl
  refine ⟨C,fun d => ?_⟩
  have hc := hC d 0 rfl
  rw [norm_iteratedFDeriv_one,fderiv_comp_add_left,add_zero] at hc
  have hd : ‖(d.i,(0:ℝ))‖ ≤ 1 := by simp [Prod.norm_def,d.hc.small]
  exact ((fderiv ℝ (profile d.g) d.origin).le_opNorm (d.i,0)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hd).trans hc)

def Eqn (d : D) := equation d.g d.origin d.i

theorem roots (d : D) : ∃ w, Root d.Eqn w := by
  apply root_exists (eq_smooth d.hg.1 (chart_mass d.hz) d.i) (eq_zero d.hz d.i)
  rw [eq_vertical d.hg.1 d.hz]
  exact d.hc.transverse

variable {w : Datum k B R A → Param → ℝ}

theorem change_uj (hR : 0 < R) (hw : ∀ d, Root d.Eqn (w d)) :
    UJ {0} (2*k) (fun d => w d ∘ change) := by
  have hu : UJ {0} (2*k) (fun d : D => fun p => d.U (d.origin+p)) :=
    translate_uj (u := fun d : D => d.U) (p := origin)
      (fun d => d.hc.smooth) (T := A) fun d => d.ha
  have hv := UJ.comp (UJ.fixed D (2*k) isCompact_singleton (p := perturb)
    (fun _ _ => perturb_sm.contDiffAt)) hu (by rintro _ p (rfl : p = 0); exact perturb_zero)
  have hs (d : D) : ContDiffAt ℝ ∞ (w d ∘ change) 0 :=
    ContDiffAt.comp 0 (by rw [change_zero]; exact (hw d).smooth.self_of_nhds) change_sm.contDiffAt
  refine ⟨?_,fun j hj => ?_⟩
  · rintro d x (rfl : x = 0)
    exact hs d
  · obtain ⟨C,hC,hb⟩ := hv.bd j hj
    refine ⟨C,hC,?_⟩
    rintro d x (rfl : x = 0)
    rw [agree_right (hs d) (hv.sm d 0 rfl) (agree d.hz d.hc hR (hw d)) j]
    exact hb d 0 rfl

def lift (p : ℝ × Triple) : Param := (p.2,(offset p.1 (blocks p.2)).2)

theorem height (d : D) : d.z.2 ∈ Icc (-1 : ℝ) 1 := by
  have hq := (abs_nonneg _).trans d.hz.1
  constructor <;> nlinarith [d.hz.2]

theorem composed_uj (hR : 0 < R) (hw : ∀ d, Root d.Eqn (w d)) :
    UJ {0} (2*k) (fun d => (w d ∘ offset d.z.2) ∘ blocks) := by
  let S : Set (ℝ × Triple) := Icc (-1) 1 ×ˢ {0}
  have hs : IsCompact S := isCompact_Icc.prod isCompact_singleton
  have hl : ContDiff ℝ ∞ lift := by unfold lift offset blocks; fun_prop
  have hp : UJ {0} (2*k) (fun d : D => fun p : Triple => (d.z.2,p)) :=
    (UJ.param _ (2*k) isCompact_Icc height).pair
      (UJ.fixed D (2*k) isCompact_singleton (p := id) fun _ _ => contDiffAt_id)
  have hu := UJ.comp hp (UJ.fixed D (2*k) hs (p := lift) (fun _ _ => hl.contDiffAt))
    (by intro d p h; exact ⟨d.height,h⟩)
  have h := UJ.comp hu (change_uj hR hw) (by
    rintro d p (rfl : p = 0)
    simp [lift,blocks_zero,offset_zero])
  exact h

theorem increment_uj (hR : 0 < R) :
    UJ {0} k (fun d : D => increment d.g d.z) := by
  choose w hw using roots (k := k) (B := B) (R := R) (A := A)
  obtain ⟨C,hC⟩ := axis_bound (k := k) (B := B) (R := R) (A := A)
  refine recover (g := fun d : D => w d ∘ offset d.z.2) (B := C) ?_ ?_ ?_ ?_ ?_ (composed_uj hR hw)
  · intro d
    have ht : Tendsto (offset d.z.2) (𝓝 0) (𝓝 0) := by
      simpa only [offset_zero] using (offset_sm d.z.2).continuous.tendsto 0
    filter_upwards [ht.eventually (hw d).smooth] with x hx using
      hx.comp _ (offset_sm _).contDiffAt
  · intro d
    filter_upwards with x
    exact (d.hg.1.contDiffAt.comp _ (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
  · intro d
    simp [increment]
  · exact fun d => offset_graph d.hg.1 d.hz (hw d)
  · intro d
    have he := congrArg abs (offset_axis d.hg.1 d.hz (hw d))
    rw [abs_mul,abs_one] at he
    exact he.ge.trans (mul_le_mul_of_nonneg_right (hC d) (abs_nonneg _))

theorem uniform (hR : 0 < R) :
    ∃ C : ℝ, ∀ d : D, ‖iteratedFDeriv ℝ k d.g d.z‖ ≤ C := by
  have hz : UJ {0} k (fun d : D => fun _ : Base => d.g d.z) := by
    apply UJ.param _ k (isCompact_Icc (a := -B) (b := B))
    intro d
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using d.hb 0 (by decide))
  have h : UJ {0} k (fun d : D => fun x => d.g (d.z+x)) := by
    apply (sum_uj (increment_uj hR) hz).congr
    intro d x _
    filter_upwards with y
    simp [increment]
  obtain ⟨C,_,hC⟩ := UJ.bound h k le_rfl
  exact ⟨C,fun d => by simpa only [iteratedFDeriv_comp_add_left,add_zero] using hC d 0 rfl⟩

end Datum

theorem oblique_jets (k : ℕ) (B R A : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ g : Scalar, SmoothOdd g → ∀ z ∈ domain g,
    (∀ j : ℕ, j ≤ 1 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) →
    ∀ (i : X) (U : Profile), Oblique g z R i U →
    (∀ n : ℕ, n ≤ 2*k → ‖iteratedFDeriv ℝ n U (chart g z)‖ ≤ A) →
      ‖iteratedFDeriv ℝ k g z‖ ≤ C := by
  obtain ⟨C,hC⟩ := Datum.uniform (k := k) (B := B) (A := A) hR
  exact ⟨C,fun g hg z hz hb i U hc ha => hC ⟨g,hg,z,hz,hb,i,U,hc,ha⟩⟩

theorem physical_jets (k : ℕ) (B R A : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ g : Scalar, SmoothOdd g →
    (∀ z ∈ domain g, ∀ j : ℕ, j ≤ 1 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) →
    ∀ z ∈ domain g, ∀ (M : ℝ) (i : Fin 5) (U : Profile), Chart g z R M i U →
    (∀ n : ℕ, n ≤ 2*k → ‖iteratedFDeriv ℝ n U (chart g z)‖ ≤ A) →
      ‖iteratedFDeriv ℝ k g z‖ ≤ C := by
  obtain ⟨C,hC⟩ := oblique_jets k B R A hR
  refine ⟨C,fun g hg hb z hz M i U hc ha => hC g hg z hz (hb z hz) (axis i) U ?_ ha⟩
  have hm : chart g z ∈ cylinder (chart g z) R := by simp [cylinder,hR.le]
  have hi : gx (profile g) (chart g z) i ≠ 0 := by
    simpa [shift,hc.control.center] using hc.transverse _ hm
  obtain ⟨h₁,h₃⟩ := available hg.1 hz hi
  exact ⟨by simp [axis,Pi.norm_single],by simp [axis,Ne.symm h₁,Ne.symm h₃],
    hc.control.smooth,hc.control.center,hi,hc.zero⟩

end Submission.Obl.Clifford__gaussianProfile.Orbit
