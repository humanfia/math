import Submission.Obl.Clifford__displacementSpatialBounds.Displacement
import Submission.Obl.Clifford__displacementMixedBounds.Mixed

/-! # Recover mixed bounds in the displacement chart, up to the initial face -/
open Set Filter Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordGraph
open Submission.Lib.CliffordDisplacement (cylinder shift)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementMixedBounds.Flow
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
open Parabolic

variable {f : Scalar} {R M : ℝ} {n : ℕ}

def SpatialEstimate (f : Scalar) (R M : ℝ) : Prop :=
  ∀ j : ℕ, ∃ A : ℝ, ∀ (o : Point) (i : Fin 5) (U : Profile),
    Submission.Lib.CliffordDisplacement.Control o R M i U →
    ∀ c : ℝ, |c| ≤ 1 → Submission.Lib.CliffordDisplacement.Flow f o R c i U →
      ∀ p ∈ cylinder o (R/2), ‖iteratedFDeriv ℝ j (fun x => U (x,p.2)) p.1‖ ≤ A

abbrev Inner (f : Scalar) (R M : ℝ) := Row f R M × Ioo (0:ℝ) (R/2)

def sectionOf (d : Inner f R M) : Section f R M (R/2) := (d.1,⟨d.2.val,d.2.property.1.le,
  d.2.property.2.le⟩)
def field (d : Inner f R M) : Profile := fun p => recenter d.1 (p+((0:X),d.2.val))

theorem field_smooth (d : Inner f R M) : ContDiff ℝ ∞ (field d) :=
  (recenter_sm d.1).comp (f := fun p => p+((0:X),d.2.val)) (contDiff_id.add contDiff_const)

theorem field_slice (d : Inner f R M) (r : ℝ) :
    cut (field d) r = cut (recenter d.1) (r + d.2.val) := by
  funext x
  simp [cut,field]

theorem field_dx (d : Inner f R M) (p : Point) :
    dx field d p = fderiv ℝ (cut (recenter d.1) (p.2 + d.2.val)) p.1 := by
  rw [← field_slice]
  exact dx_cut d p (field_smooth d).contDiffAt

theorem field_hessian (d : Inner f R M) (p : Point) :
    dx (dx field) d p = dd (cut (recenter d.1) (p.2 + d.2.val)) p.1 := by
  have hh : ContDiffAt ℝ ∞ (dx field d) p :=
    (deriv_smooth ((field_smooth d).contDiffAt (x := p))).clm_comp contDiffAt_const
  rw [dx_cut d p hh]
  simp only [field_dx,dd]

theorem field_spatial (hR : 0 < R) (h : SpatialEstimate f R M) :
    Spatial (field (f := f) (R := R) (M := M)) := by
  refine ⟨fun d => Eventually.of_forall fun p => (field_smooth d).contDiffAt,fun n =>
    ⟨fun d x _ => cut_sm (s := 0) (field_smooth d).contDiffAt,fun j _ => ?_⟩⟩
  obtain ⟨A,hA⟩ := h j
  refine ⟨max A 0,le_max_right _ _,?_⟩
  rintro d x (rfl : x = 0)
  let w := d.1
  have hp : ((0:X),d.2.val)+w.o ∈ cylinder w.o (R/2) :=
    mem_cylinder _ (mem_closedBall_self (by positivity))
      ⟨d.2.property.1.le,d.2.property.2.le⟩
  have he := hA w.o w.i w.U w.ok w.c w.small w.solve _ hp
  change ‖iteratedFDeriv ℝ j (cut (field d) 0) 0‖ ≤ _
  rw [field_slice,zero_add]
  simp only [Pi.one_apply,mul_one]
  change ‖iteratedFDeriv ℝ j (fun y => w.U (y+w.o.1,d.2.val+w.o.2)) 0‖ ≤ _
  rw [iteratedFDeriv_comp_add_right (f := fun x => w.U (x,d.2.val+w.o.2))]
  exact he.trans (le_max_left _ _)

def state (d : Inner f R M) (p : Point) : Data :=
  ((d.1.o,axis d.1.i,d.1.c,p.2 + d.2.val),p.1,field d p,dx field d p)

theorem state_mixed (hR : 0 < R) (h : Mixed n (field (f := f) (R := R) (M := M))) :
    Mixed n (state (f := f) (R := R) (M := M)) := by
  let g : (Fixed × Point) × OneJet X → Data := fun z =>
    ((z.1.1.1,z.1.1.2.1,z.1.1.2.2.1,z.1.2.2+z.1.1.2.2.2),z.1.2.1,z.2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hp := parameter (E := X) (compact_parameters (R/2))
    (fun d : Inner f R M => fixed (sectionOf d)) (fun _ => fixed_mem hR _) n
  exact ((hp.pair (identity _ _ n)).pair (h.pair h.dx)).post hg

theorem state_eq (d : Inner f R M) (p : Point) (hs : p.2 + d.2.val ∈ Icc 0 (R/2)) :
    state d p = inputs (d.1,⟨p.2 + d.2.val,hs⟩) p.1 := by
  rw [state,field_dx]
  have hh : field d p = recenter d.1 (p.1,p.2 + d.2.val) := congrArg (recenter d.1) (Prod.ext (add_zero _) rfl)
  rw [hh]
  rfl

theorem field_time (d : Inner f R M) (hR : 0 < R) :
    ∀ᶠ p in 𝓝 (0 : Point), time field d p =
      force f (state d p) - Submission.Obl.Clifford__displacementSpatialBounds.Flow.matrix (state d p) (dx (dx field) d p) := by
  have hs : Tendsto (fun p : Point => p.2 + d.2.val) (𝓝 0) (𝓝 d.2.val) := by
    have ha : Tendsto (fun p : Point => p.2 + d.2.val) (𝓝 0) (𝓝 (0+d.2.val)) :=
      (continuousAt_snd (p := (0 : Point))).tendsto.add tendsto_const_nhds
    simpa using ha
  have hx : Tendsto (fun p : Point => p.1) (𝓝 0) (𝓝 0) := continuousAt_fst
  filter_upwards [hs.eventually (isOpen_Ioo.mem_nhds d.2.property),
    hx.eventually (closedBall_mem_nhds (0:X) hR)] with p h₁ h₂
  have hv : p.2 + d.2.val ∈ Icc 0 (R/2) := Ioo_subset_Icc_self h₁
  rw [state_eq d p hv,field_hessian,eq_sub_iff_add_eq',time]
  unfold field
  rw [fderiv_comp_add_right]
  have hh := solve (f := f) (R := R) (M := M) (b := R/2)
    (d.1,⟨p.2 + d.2.val,hv⟩) h₂ (by linarith)
  rw [show p + ((0:X),d.2.val) = (p.1,p.2+d.2.val) from Prod.ext (add_zero _) rfl]
  exact hh

theorem field_mixed (hf : SmoothOdd f) (hR : 0 < R) (h : SpatialEstimate f R M) (n : ℕ) :
    Mixed n (field (f := f) (R := R) (M := M)) := by
  have hs := field_spatial hR h
  induction n with
  | zero => exact hs.start
  | succ n ih =>
    apply Mixed.step hs
    obtain ⟨D,hD,hm,he⟩ := compact_inputs (f := f) (M := M) (b := R/2) hR
      isCompact_singleton (singleton_subset_iff.mpr (mem_closedBall_self hR.le)) (by linarith)
    have ha (d : Inner f R M) : state d 0 ∈ D := by
      have ht : (0 : Point).2 + d.2.val ∈ Icc 0 (R/2) := by
        simpa using Ioo_subset_Icc_self d.2.property
      rw [state_eq d 0 ht]
      exact hm _ rfl
    have hb := state_mixed hR ih
    have hh : Mixed n (fun d : Inner f R M => force f ∘ state d) := by
      apply hb.comp hD _ ha
      intro x hx
      filter_upwards [shifted_sm.continuous.continuousAt.eventually
        (isOpen_compl_singleton.mem_nhds (he x hx))] with y hy using force_sm hf hy
    have hM := hb.post (show ContDiff ℝ ∞ Submission.Obl.Clifford__displacementSpatialBounds.Flow.matrix from metric_smooth.comp vector_sm)
    have hg : ContDiff ℝ ∞ (fun z : ℝ × Symb X × Hess X => z.1 - z.2.1 z.2.2) :=
      contDiff_fst.sub (contDiff_snd.fst.clm_apply contDiff_snd.snd)
    exact ((hh.pair (hM.pair ih.dx.dx)).post hg).congr fun d => field_time d hR

theorem at_center (hf : SmoothOdd f) (hR : 0 < R) (h : SpatialEstimate f R M) (n : ℕ) :
    ∃ A : ℝ, ∀ d : Row f R M, ‖iteratedFDeriv ℝ n d.U d.o‖ ≤ A := by
  obtain ⟨A,_,hA⟩ := UJ.bound (field_mixed hf hR h n).full n le_rfl
  refine ⟨A,fun d => ?_⟩
  have ht : Tendsto (fun s : ℝ => ((0:X),s)+d.o) (𝓝[>] 0) (𝓝 d.o) := by
    have ht' : Continuous (fun s : ℝ => ((0:X),s)+d.o) := by fun_prop
    simpa only [show ((0:X),(0:ℝ)) = (0:Point) from rfl,zero_add] using (ht'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_of_tendsto (((d.ok.smooth.continuous_iteratedFDeriv (m := n)
    (by simp)).tendsto _).comp ht).norm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show 0 < R/2 by positivity))] with s hs ht'
  have hh := hA (d,⟨s,hs,ht'⟩) 0 rfl
  unfold field at hh
  rw [iteratedFDeriv_comp_add_right,zero_add] at hh
  unfold recenter at hh
  rw [iteratedFDeriv_comp_add_right] at hh
  exact hh

theorem mixed_bounds (f : Scalar) (R M : ℝ) (hf : SmoothOdd f) (hR : 0 < R)
    (h : SpatialEstimate f R M) (j : ℕ) :
    ∃ A : ℝ, ∀ (o : Point) (i : Fin 5) (U : Profile),
      Submission.Lib.CliffordDisplacement.Control o R M i U →
      ∀ c : ℝ, |c| ≤ 1 → Submission.Lib.CliffordDisplacement.Flow f o R c i U →
        ∀ n : ℕ, n ≤ j → ‖iteratedFDeriv ℝ n U o‖ ≤ A := by
  choose B hB using at_center hf hR h
  refine ⟨(Finset.range (j+1)).sup' (Finset.nonempty_range_add_one) B,
    fun o i U hU c hc he n hn => ?_⟩
  exact (hB n ⟨o,i,U,hU,c,hc,he⟩).trans (Finset.le_sup' B (Finset.mem_range.mpr (by omega)))

end Submission.Obl.Clifford__displacementMixedBounds.Flow
