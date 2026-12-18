import Submission.Obl.Clifford__prescribedLocalStep.Chart

/-! # Quasilinear interior estimates with two independent small parameters

Use the elliptic jet bootstrap with scale l = r e² and shift u = d e.
Both ratios r and d lie in the unit interval. Taking the secant at zero
amplitude with those ratios fixed avoids dividing by the operator scale. -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordElliptic.Eqn (Family J_wt J_jet arg_compact wt_comp)
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep.Interior

abbrev Ratios := ℝ × ℝ
abbrev Data := Ratios × Args Y
abbrev Input := ℝ × Data

def box : Set Ratios := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def readState (z : Input) : State Y :=
  (z.2.1.1*z.1^2,z.2.2.1,z.2.2.2.1,z.1 • z.2.2.2.2)

def matrix (P : Eqn Y) (z : Input) := P.A (readState z)

def lower (P : Eqn Y) (G : State Y → ℝ) (z : Input) :=
  -(P.B (readState z) + z.2.1.2*z.1 * G (readState z))

def Valid (U : Set Y) (R : ℝ) (P : Eqn Y) (G : State Y → ℝ) :=
  P.Regular U R ∧ ∀ z : State Y, z.2.1 ∈ U → |z.2.2.2.1| ≤ R → ContDiffAt ℝ ∞ G z

def good (U : Set Y) (z : Data) : Prop :=
  z.1 ∈ box ∧ z.2.1 ∈ U ∧ |z.2.2.2.1| ≤ 1

variable {I : Type} {U K : Set Y} {R : ℝ} {P : Eqn Y} {G : State Y → ℝ}
  {e b : I → ℝ} {r : I → Ratios} {v w : I → Y → ℝ}

structure Ranges (R : ℝ) (e b : I → ℝ) (r : I → Ratios) : Prop where
  pos : ∀ i, 0 < e i ∧ e i ≤ R
  param : ∀ i, b i ∈ Icc (0:ℝ) 1
  ratios : ∀ i, r i ∈ box

def data (r : I → Ratios) (b : I → ℝ) (v : I → Y → ℝ) (i : I) (x : Y) : Data :=
  (r i,args (v i) (b i) x)

def input (e : I → ℝ) (r : I → Ratios) (b : I → ℝ) (v : I → Y → ℝ) (i : I) (x : Y) : Input :=
  (e i,data r b v i x)

def coeff (P : Eqn Y) (e : I → ℝ) (r : I → Ratios) (b : I → ℝ) (v : I → Y → ℝ)
    (i : I) (x : Y) := matrix P (input e r b v i x)

theorem Ranges.mem (h : Ranges R e b r) (i : I) : e i ∈ Icc 0 R :=
  ⟨(h.pos i).1.le,(h.pos i).2⟩

theorem compact_data (hv : Family U v) (hr : Ranges R e b r)
    (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ S : Set Data, IsCompact S ∧ (∀ i, MapsTo (data r b v i) K S) ∧ ∀ z ∈ S, good U z := by
  obtain ⟨T,hT,hM,hp⟩ := arg_compact hv hr.param hk hs
  refine ⟨box ×ˢ T,(isCompact_Icc.prod isCompact_Icc).prod hT,
    fun i _ h => ⟨hr.ratios i,hM i h⟩,fun z hz => ⟨hz.1,hp _ hz.2⟩⟩

theorem state_range {z : Input} (he : z.1 ∈ Icc 0 R) (h : good U z.2) :
    (readState z).2.1 ∈ U ∧ |(readState z).2.2.2.1| ≤ R ∧ 0 ≤ (readState z).1 :=
  ⟨h.2.1,Eqn.point_ok (z.1,z.2.2) he h.2.2,mul_nonneg h.1.1.1 (sq_nonneg _)⟩

theorem smooth_read : ContDiff ℝ ∞ readState := by unfold readState; fun_prop

theorem coefficients (hg : Valid U R P G) {z : Input} (he : z.1 ∈ Icc 0 R) (h : good U z.2) :
    ContDiffAt ℝ ∞ (matrix P) z ∧ ContDiffAt ℝ ∞ (lower P G) z ∧ Ell (matrix P z) := by
  obtain ⟨hy,hj,hl⟩ := state_range he h
  have ha := hg.1.sm _ hy hj
  have hc := (hg.2 _ hy hj).comp z smooth_read.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun p : Input => p.2.1.2*p.1) z := by fun_prop
  exact ⟨ha.1.comp z smooth_read.contDiffAt,
    ((ha.2.comp z smooth_read.contDiffAt).add (hd.mul hc)).neg,hg.1.ell _ hy hj hl⟩

theorem elliptic (hg : Valid U R P G) (hv : Family U v) (hr : Ranges R e b r)
    (hk : IsCompact K) (hs : K ⊆ U) : ∃ c, Uniform (coeff P e r b v) K c := by
  obtain ⟨S,hS,hM,hp⟩ := compact_data hv hr hk hs
  apply uniform_of_compact (S := matrix P '' (Icc 0 R ×ˢ S))
  · apply (isCompact_Icc.prod hS).image_of_continuousOn
    exact fun _ hz => (coefficients hg hz.1 (hp _ hz.2)).1.continuousAt.continuousWithinAt
  · rintro _ ⟨z,hz,rfl⟩
    exact (coefficients hg hz.1 (hp _ hz.2)).2.2
  · exact fun i x hx => ⟨input e r b v i x,⟨hr.mem i,hM i hx⟩,rfl⟩


def Solution (U : Set Y) (P : Eqn Y) (G : State Y → ℝ)
    (e : I → ℝ) (r : I → Ratios) (b : I → ℝ) (v : I → Y → ℝ) : Prop :=
  ∀ i, ∀ x ∈ U, applyLaw P G ((r i).1*(e i)^2) ((r i).2*e i) (b i) x
    (e i • oneJet (v i) x) (e i • dd (v i) x) = 0

theorem normalized (hr : Ranges R e b r) (h : Solution U P G e r b v)
    (i : I) (x : Y) (hx : x ∈ U) :
    op (coeff P e r b v i) (v i) x = (e i)⁻¹ * lower P G (input e r b v i x) := by
  let z := input e r b v i x
  have he : P.A (readState z) (e i • dd (v i) x) + P.B (readState z)
      + (r i).2*e i*G (readState z) = 0 := h i x hx
  rw [map_smul,smul_eq_mul,add_assoc] at he
  change P.A (readState z) (dd (v i) x) =
    (e i)⁻¹ * -(P.B (readState z) + (r i).2*e i*G (readState z))
  rw [← eq_neg_of_add_eq_zero_left he,inv_mul_cancel_left₀ (hr.pos i).1.ne']

theorem lower_zero (ho : IsOpen U) (hg : Valid U R P G) {z : Data} (hz : good U z) :
    ∀ᶠ y in 𝓝 z, lower P G (0,y) = 0 := by
  filter_upwards [continuousAt_snd.fst.eventually (ho.mem_nhds hz.2.1)] with y hy
  simp [lower,readState,hg.1.base _ hy]

theorem solution_bounds (ho : IsOpen U) (hg : Valid U R P G) (hv : Family U v)
    (hr : Ranges R e b r) (h : Solution U P G e r b v) (n : ℕ) :
    ∀ K, IsCompact K → K ⊆ U → UJ K n v := by
  apply bootstrap (A := coeff P e r b v) ho hv.sm
  intro K hk hs m hm hu
  have hpar := UJ.param K m (show IsCompact box from isCompact_Icc.prod isCompact_Icc) hr.ratios
  have hbase := UJ.fixed I m hk (p := id) (fun _ _ => contDiffAt_id)
  have hb := UJ.param K m isCompact_Icc hr.param
  have hd : J K m (weight v m) (data r b v) :=
    (J_wt hpar v).pair ((J_wt hbase v).pair ((J_wt hb v).pair (J_jet hm hu)))
  obtain ⟨S,hS,hM,hp⟩ := compact_data hv hr hk hs
  have hI : J K m (weight v m) (input e r b v) :=
    (J_wt (UJ.param K m isCompact_Icc hr.mem) v).pair hd
  have hmat : UJ (Icc 0 R ×ˢ S) m (fun _ : I => matrix P) :=
    UJ.fixed I m (isCompact_Icc.prod hS) (fun _ hz => (coefficients hg hz.1 (hp _ hz.2)).1)
  have hL := secant (f := lower P G) hS hr.pos hg.1.pos
    (fun a ha z hz => (coefficients (z := (a,z)) hg ha (hp _ hz)).2.1)
    (fun _ hz => lower_zero ho hg (hp _ hz)) m
  refine ⟨elliptic hg hv hr hk hs,wt_comp hm hI hmat (fun i _ h' => ⟨hr.mem i,hM i h'⟩),
    (wt_comp hm hd hL hM).congr ?_⟩
  intro i x hx
  exact (ho.eventually_mem (hs hx)).mono fun y hy => normalized hr h i y hy

end Submission.Obl.Clifford__prescribedLocalStep.Interior
