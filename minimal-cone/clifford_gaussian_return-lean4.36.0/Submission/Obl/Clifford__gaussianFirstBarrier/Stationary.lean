import Submission.Obl.Clifford__gaussianFirstBarrier.Contact

/-! ## The physical equation and its derivative in the first squared radius -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordStripDrive (Amplitude Solves)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripCommute (dr_at dt_at swap Slots along_line)
open Submission.Lib.CliffordTriangle.Cylinder (D_split)
open Submission.Lib.CliffordDrivenTriangle (K gap weight length_bound)
open Submission.Lib.CliffordSupport.Quadratic (bias)
open Submission.Lib.CliffordSignedSystem (L P Q)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian

variable {f A : ℝ × ℝ → ℝ} {r q t : ℝ} {p z : Grid}

def Grid.b (p : Grid) := (p.u+p.v)/2
def Grid.c (p : Grid) := (p.u-p.v)/2

def size (r q : ℝ) (p : Grid) := L 0 r q p.a (q*p.b) (p.a+q*p.c)

def rest (r q : ℝ) (p : Grid) := low r q p.a p.b p.c (p.a+q*p.c)

def loadAt (f : Function2) (t r q : ℝ) (p : Grid) :=
  t * (f (r,q*p.a)/q * Real.sqrt (size r q p)^3)

def eqn (f : Function2) (t r q : ℝ) (p : Grid) :=
  form r q p p.i p.j p.h + rest r q p + 8*r*D r q p*(p.c/q) + loadAt f t r q p

def pack (p : Grid) : Slots := (p.a,p.u,p.v,p.i,p.j,p.h)

def unpack (a : Slots) : Grid := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2⟩

def total (f : Function2) (t : ℝ) (x : ℝ × ℝ × Slots) :=
  eqn f t x.1 x.2.1 (unpack x.2.2)

theorem physical (j : Jet) : (grid j).b = j.a ∧ (grid j).c = j.b := by
  simp only [Grid.b,Grid.c,grid]; constructor <;> ring

theorem size_eq (r q : ℝ) (j : Jet) :
    size r q (grid j) = Submission.Lib.CliffordDrivenTriangle.length 0 r q j := by
  rw [size,(physical j).1,(physical j).2,Submission.Lib.CliffordDrivenTriangle.length,
    (split r q j).2]
  rfl

theorem holds (ha : Amplitude A) (he : Solves 1 f t A) (hp : (r,q) ∈ domain) (hq : q ≠ 0) :
    eqn f t r q (read A (r,q)) = 0 := by
  have h := law ha he hp
  dsimp only [main] at h
  rw [transform] at h
  apply mul_left_cancel₀ hq
  rw [mul_zero,eqn,read,rest,loadAt,size,(physical _).1,(physical _).2,D]
  rw [show (grid (jet A (r,q))).a = (jet A (r,q)).y from rfl]
  unfold length at h
  convert h using 1
  field_simp

theorem diff (hf : Differentiable ℝ f) (hq : q ≠ 0) (hs : 0 < size r q p) :
    DifferentiableAt ℝ (total f t) (r,q,pack p) := by
  let G := fun x : ℝ × ℝ × Slots => size x.1 x.2.1 (unpack x.2.2)
  have hg : DifferentiableAt ℝ G (r,q,pack p) := by
    unfold G
    dsimp only [size,unpack,Grid.b,Grid.c,L,K,weight,bias,gap]
    fun_prop
  have hu : DifferentiableAt ℝ (fun x => Real.sqrt (G x)) (r,q,pack p) :=
    hg.sqrt (show G (r,q,pack p) ≠ 0 from hs.ne')
  have hl : DifferentiableAt ℝ
      (fun x : ℝ × ℝ × Slots => loadAt f t x.1 x.2.1 (unpack x.2.2)) (r,q,pack p) := by
    change DifferentiableAt ℝ
      (fun x : ℝ × ℝ × Slots => t*(f (x.1,x.2.1*x.2.2.1)/x.2.1*Real.sqrt (G x)^3)) _
    fun_prop (disch := exact hq)
  unfold total eqn
  apply DifferentiableAt.add _ hl
  dsimp only [form,X,Y,B,D,o,x,y,up,down,rest,unpack,Grid.b,Grid.c,low,m₁,m₂,K,
    P,Q,gap,weight,L,n₀,axial,zeroPart,bias]
  fun_prop (disch := exact hq)

theorem smooth_dy (ha : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (dy A) :=
  contDiff_iff_contDiffAt.mpr fun _ => (dr_at ha.contDiffAt).sub (dt_at ha.contDiffAt)

theorem read_dy (ha : ContDiff ℝ ∞ A) (p : ℝ × ℝ) :
    dx (dy A) p = (read A p).j ∧ dy (dy A) p = (read A p).h := by
  have h₁ := (dr_at (ha.contDiffAt (x := p))).differentiableAt (by simp)
  have h₂ := (dt_at (ha.contDiffAt (x := p))).differentiableAt (by simp)
  have h₃ : dr (dy A) p = dr (dr A) p - dr (dt A) p := by
    rw [show dy A = dr A - dt A from rfl,dr,fderiv_sub h₁ h₂]; rfl
  have h₄ : dt (dy A) p = dt (dr A) p - dt (dt A) p := by
    rw [show dy A = dr A - dt A from rfl,dt,fderiv_sub h₁ h₂]; rfl
  change dr (dy A) p + dt (dy A) p = _ ∧ dr (dy A) p - dt (dy A) p = _
  simp only [read,grid,jet,h₃,h₄,swap ha.contDiffAt]
  constructor <;> ring

theorem along_x (ha : ContDiff ℝ ∞ A) (r q : ℝ) :
    HasDerivAt (fun s : ℝ => A (r+s,q+s)) (dx A (r,q)) 0 := by
  have h : HasDerivAt (fun s : ℝ => (r+s,q+s)) (1,1) 0 :=
    ((hasDerivAt_id' 0).const_add r).prodMk ((hasDerivAt_id' 0).const_add q)
  apply ((ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h).congr_deriv
  simp only [add_zero]
  simpa [dx] using! D_split A (1,1) (r,q)

theorem pack_eq (ha : ContDiff ℝ ∞ A) (p : ℝ × ℝ) :
    pack (read A p) = (A p,dx A p,dy A p,dx (dx A) p,dy (dx A) p,dy (dy A) p) := by
  rw [(read_dy ha p).2,show dx (dx A) p = _ from (read_dx ha p).2.1,
    show dy (dx A) p = _ from (read_dx ha p).2.2]
  rfl

theorem commute (ha : ContDiff ℝ ∞ A) : dx (dy A) = dy (dx A) := by
  funext z
  exact (read_dy ha z).1.trans (read_dx ha z).2.2.symm

theorem trajectory (ha : ContDiff ℝ ∞ A) (r q : ℝ) :
    HasDerivAt (fun s : ℝ => (r+s,q+s,pack (read A (r+s,q+s))))
      (1,1,pack (read (dx A) (r,q))) 0 := by
  simp_rw [pack_eq ha,pack_eq (smooth_dx ha)]
  have hv := along_x (smooth_dy ha) r q
  have hx := along_x (smooth_dy (smooth_dx ha)) r q
  have hy := along_x (smooth_dy (smooth_dy ha)) r q
  rw [commute ha] at hv
  rw [commute (smooth_dx ha)] at hx
  rw [commute (smooth_dy ha),commute ha] at hy
  exact ((hasDerivAt_id' 0).const_add r).prodMk (((hasDerivAt_id' 0).const_add q).prodMk
    ((along_x ha r q).prodMk ((along_x (smooth_dx ha) r q).prodMk (hv.prodMk
      ((along_x (smooth_dx (smooth_dx ha)) r q).prodMk (hx.prodMk hy))))))

structure Critical (f : Function2) (t r q : ℝ) (p z : Grid) : Prop where
  value : eqn f t r q p = 0
  smooth : DifferentiableAt ℝ (total f t) (r,q,pack p)
  tangent : fderiv ℝ (total f t) (r,q,pack p) (1,1,pack z) = 0

theorem critical (hf : Differentiable ℝ f) (ha : Amplitude A) (hm : Margins (1/100) A)
    (he : Solves 1 f t A) (hp : (r,q) ∈ domain) (hr : r < 1) (hq : q ≠ 0) :
    Critical f t r q (read A (r,q)) (read (dx A) (r,q)) := by
  have hs : 0 < size r q (read A (r,q)) := by
    rw [read,size_eq]
    have h := length_bound (l := 0) le_rfl hp (jet A (r,q)) (hm.upper _ hp)
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.0199) (h.1.trans h.2)
  have hd := diff (t := t) hf hq hs
  refine ⟨holds ha he hp hq,hd,?_⟩
  let b := fun u : ℝ => (r+u,q+u,pack (read A (r+u,q+u)))
  have hb : b 0 = (r,q,pack (read A (r,q))) := by simp [b]
  rw [← hb] at hd ⊢
  have h : HasDerivWithinAt (fun s => total f t (b s)) 0 (Ici 0) 0 := by
    apply (hasDerivWithinAt_const (s := Ici (0:ℝ)) 0 (0:ℝ)).congr_of_eventuallyEq
    · have hu : ∀ᶠ s : ℝ in 𝓝 0, r+s < 1 ∧ q+s ≠ 0 := by
        have hl : ContinuousAt (fun u : ℝ => r+u) 0 := by fun_prop
        have hk : ContinuousAt (fun u : ℝ => q+u) 0 := by fun_prop
        exact (hl.eventually (gt_mem_nhds (by simpa using hr))).and
          (hk.eventually (isOpen_ne.mem_nhds (by simpa using hq)))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu] with s hs hu'
      have hk : (r+s,q+s) ∈ domain :=
        ⟨(abs_add_le ..).trans (add_le_add hp.1 (abs_of_nonneg hs).le),hu'.1.le⟩
      exact holds ha he hk hu'.2
    · rw [hb]; exact holds ha he hp hq
  have hU := uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr le_rfl)
  exact ((hd.hasFDerivAt.comp_hasDerivAt 0 (trajectory ha.1 r q)).hasDerivWithinAt.derivWithin
    hU).symm.trans (h.derivWithin hU)

def line (p z : Grid) (s : ℝ) : Grid :=
  ⟨p.a+s*z.a,p.u+s*z.u,p.v+s*z.v,p.i+s*z.i,p.j+s*z.j,p.h+s*z.h⟩
def flow (f : Function2) (t r q : ℝ) (p z : Grid) (s : ℝ) :=
  eqn f t (r+s) (q+s) (line p z s)

theorem along (hd : DifferentiableAt ℝ (total f t) (r,q,pack p)) (z : Grid) :
    HasDerivAt (flow f t r q p z) (fderiv ℝ (total f t) (r,q,pack p) (1,1,pack z)) 0 := by
  have he : flow f t r q p z = fun s : ℝ => total f t ((r,q,pack p) + s • (1,1,pack z)) := by
    funext s; simp [flow,total,line,pack,unpack]
  rw [he]
  exact along_line hd _

theorem Critical.stationary (h : Critical f t r q p z) :
    HasDerivAt (flow f t r q p z) 0 0 := (along h.smooth z).congr_deriv h.tangent

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
