import Submission.Obl.Clifford__prescribedLocalStep.Elliptic

/-! # Jet bounds for directions on a prescribed path -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordElliptic.Eqn (Family J_wt J_jet arg_compact wt_comp)
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep.Interior

abbrev LinearInput := Input × Hess Y × OneJet Y
local instance : IsBoundedSMul ℝ (Hess Y) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Hess Y)

def inc (k : OneJet Y) : State Y := (0,0,0,k)

def right (P : Eqn Y) (G : State Y → ℝ) (z : LinearInput) : ℝ :=
  let d := inc z.2.2
  let p := readState z.1;
  -(fderiv ℝ P.A p d (z.1.1 • z.2.1) + fderiv ℝ P.B p d +
    z.1.2.1.2*z.1.1*fderiv ℝ G p d)

variable {I : Type} {U K : Set Y} {R : ℝ} {P : Eqn Y} {G : State Y → ℝ}
  {e b : I → ℝ} {r : I → Ratios} {v w : I → Y → ℝ}

theorem right_smooth (hg : Valid U R P G) {z : LinearInput}
    (he : z.1.1 ∈ Icc 0 R) (hd : good U z.1.2) :
    ContDiffAt ℝ ∞ (right P G) z := by
  obtain ⟨hx,hj,_⟩ := state_range (z := z.1) he hd
  obtain ⟨ha,hb⟩ := hg.1.sm _ hx hj
  have h : ContDiffAt ℝ ∞ (fun y : LinearInput => readState y.1) z :=
    smooth_read.contDiffAt.comp z contDiffAt_fst
  have k : ContDiffAt ℝ ∞ (fun y : LinearInput => inc y.2.2) z := by unfold inc; fun_prop
  have d := ((deriv_smooth ha).comp z h).clm_apply k
  have hL := ((deriv_smooth hb).comp z h).clm_apply k
  have hG := ((deriv_smooth (hg.2 _ hx hj)).comp z h).clm_apply k
  have hu : ContDiffAt ℝ ∞ (fun y : LinearInput => y.1.2.1.2*y.1.1) z := by fun_prop
  exact (((d.clm_apply (contDiffAt_fst.fst.smul contDiffAt_snd.fst)).add hL).add
    (hu.mul hG)).neg

def Direction (U : Set Y) (P : Eqn Y) (G : State Y → ℝ)
    (e : I → ℝ) (r : I → Ratios) (b : I → ℝ) (v w : I → Y → ℝ) : Prop :=
  ∀ i, ∀ x ∈ U, deriv (fun s : ℝ => applyLaw P G ((r i).1*(e i)^2+s^2)
    ((r i).2*e i) (b i) x (e i • oneJet (v i) x + s • oneJet (w i) x)
      (e i • dd (v i) x + s • dd (w i) x)) 0 = 0

theorem slope_eval (p : State Y) (B D : Hess Y) (k : OneJet Y) (u : ℝ)
    (ha : ContDiffAt ℝ ∞ P.A p) (hb : ContDiffAt ℝ ∞ P.B p) (hg : ContDiffAt ℝ ∞ G p)
    (hd : deriv (fun s : ℝ => applyLaw P G (p.1+s^2) u p.2.2.1 p.2.1
      (p.2.2.2+s • k) (B+s • D)) 0 = 0) :
    P.A p D = -(fderiv ℝ P.A p (inc k) B + fderiv ℝ P.B p (inc k) +
      u*fderiv ℝ G p (inc k)) := by
  let c (s : ℝ) : State Y := (p.1+s^2,p.2.1,p.2.2.1,p.2.2.2+s • k)
  have dc : HasDerivAt c (inc k) 0 := by
    have a : HasDerivAt (fun s : ℝ => p.1+s^2) 0 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_add p.1
    have d : HasDerivAt (fun s : ℝ => p.2.2.2+s • k) k 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const k).const_add p.2.2.2
    exact a.prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk d))
  have dD : HasDerivAt (fun s : ℝ => B+s • D) D 0 := by
    have d := ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add B
    rw [one_smul ℝ D] at d
    exact d
  have h0 : c 0 = p := by simp [c]
  rw [← h0] at ha hb hg
  have da := (ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dc
  have db := (hb.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dc
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dc
  have e := (((da.clm_apply dD).fun_add db).fun_add (dg.const_mul u)).deriv.symm.trans hd
  have hB : B + (0:ℝ) • D = B := by ext a b; simp
  simp only [Function.comp_apply,h0,hB] at e
  linarith only [e]

theorem differentiated (hg : Valid U R P G) (hv : Family U v) (hr : Ranges R e b r)
    (hd : Direction U P G e r b v w) (i : I) (x : Y) (hx : x ∈ U) :
    op (coeff P e r b v i) (w i) x =
      right P G (input e r b v i x, dd (v i) x, oneJet (w i) x) := by
  let z := input e r b v i x
  obtain ⟨hy,hj,_⟩ := state_range (z := z) (hr.mem i) ⟨hr.ratios i,hx,hv.small i x hx⟩
  have h := hg.1.sm _ hy hj
  exact slope_eval (readState z) (e i • dd (v i) x) (dd (w i) x) (oneJet (w i) x)
    ((r i).2*e i) h.1 h.2 (hg.2 _ hy hj) (hd i x hx)


set_option maxHeartbeats 500000 in
theorem direction_bounds (ho : IsOpen U) (hg : Valid U R P G) (hv : Family U v)
    (hr : Ranges R e b r) (hs : Solution U P G e r b v) (hw : Family U w)
    (hd : Direction U P G e r b v w) (n : ℕ) :
    ∀ K, IsCompact K → K ⊆ U → UJ K n w := by
  apply bootstrap (A := coeff P e r b v) ho hw.sm
  intro K hk hu m hm h
  have hsol := solution_bounds ho hg hv hr hs (m+2) K hk hu
  have hD : UJ K m (fun i => dd (v i)) := (hsol.diff (m := m+1) le_rfl).diff le_rfl
  have hjet : UJ K m (fun i => oneJet (v i)) := jet_family (hsol.mono (by omega))
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hz : UJ K m (input e r b v) :=
    (UJ.param K m isCompact_Icc hr.mem).pair ((UJ.param K m hbox hr.ratios).pair
      ((UJ.fixed I m hk (p := id) (fun _ _ => contDiffAt_id)).pair
        ((UJ.param K m isCompact_Icc hr.param).pair hjet)))
  obtain ⟨S,hS,hM,hp⟩ := compact_data hv hr hk hu
  let T := Icc 0 R ×ˢ S
  have ht : IsCompact T := isCompact_Icc.prod hS
  have hit (i) : MapsTo (input e r b v i) K T := fun _ hx => ⟨hr.mem i,hM i hx⟩
  have hM' : UJ T m (fun _ : I => matrix P) :=
    UJ.fixed I m ht (fun _ hy => (coefficients hg hy.1 (hp _ hy.2)).1)
  refine ⟨elliptic hg hv hr hk hu,J_wt (UJ.comp hz hM' hit) w,?_⟩
  obtain ⟨D,hDc,hDm⟩ := UJ.bounded hD
  obtain ⟨L,hLc,hLm⟩ := UJ.bounded (jet_family (n := 2) (hw.sm K hk hu))
  have hright : UJ (T ×ˢ D ×ˢ L) m (fun _ : I => right P G) :=
    UJ.fixed I m (ht.prod (hDc.prod hLc)) (fun _ hy => right_smooth hg hy.1.1 (hp _ hy.1.2))
  have hdata := (J_wt hz w).pair ((J_wt hD w).pair (J_jet hm h))
  apply (wt_comp hm hdata hright (fun i _ hx => ⟨hit i hx,hDm i hx,hLm i hx⟩)).congr
  intro i x hx
  exact (ho.eventually_mem (hu hx)).mono fun y hy => differentiated hg hv hr hd i y hy

end Submission.Obl.Clifford__prescribedLocalStep.Interior
