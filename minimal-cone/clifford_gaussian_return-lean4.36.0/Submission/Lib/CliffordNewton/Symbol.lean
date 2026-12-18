import Submission.Lib.CliffordSupport
import Submission.Lib.CliffordTriangle.Equation
import Submission.Lib.CliffordJets

/-! # The triangle operator on six scalar jet entries
The fourth (zero-based) entry is the sum of the two mixed derivatives.
Only operations on real numbers are needed to compute the symbol.
-/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordJets (JetTendsto)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNewton

abbrev Vec := Fin 6 → ℝ
abbrev Family := Triple → ℝ

def read (v : Vec) : Jet := ⟨v 0,v 1,v 2,v 3,v 4,v 5⟩

def entries (A : Shape) (p : Pair) : Vec :=
  let u := jet A p
  ![u.y,u.a,u.b,u.c,u.d,u.e]

def jets (A : Family) (p : Triple) := entries (fun z => A (p.1,z)) p.2

def tt (q : ℝ) (j : Jet) := Cylinder.prod (Cylinder.tAxis q) j
def dd (r q : ℝ) (j : Jet) :=
  let h := Cylinder.prod (Cylinder.rAxis r) (Cylinder.prod j j)
  tt q ⟨1-h.y,-h.a,-h.b,-h.c,-h.d,-h.e⟩

def proj (r q a : ℝ) : Coeff :=
  let k := 1 + r*a^2
  ⟨q*a^2/k, 2*r*a/k, 1/k⟩
def con (u : Jet) (p : Coeff) : Coeff :=
  ⟨-u.a-u.b*p.r, 1-u.b*p.t, -u.b*p.Q⟩
def second (u v : Jet) (n : Coeff) : Curv :=
  ⟨n.t*u.c+n.Q*v.c,n.t*u.d+n.Q*v.d,n.t*u.e+n.Q*v.e⟩

def symbol (p : Triple) (w : Vec) : ℝ :=
  let r := p.2.1
  let q := p.2.2
  let u := tt q (read w)
  let v := dd r q (read w)
  let P := proj r q (w 0)
  let n := con u P
  op p.1 (r,u.y,v.y) n P (second u v n)

variable {A : Shape} {p : Pair}

theorem jet_T (ha : ContDiff ℝ ∞ A) (p : Pair) :
    jet (T A) p = tt p.2 (jet A p) := by
  delta T
  rw [Cylinder.jet_prod contDiffAt_snd ha.contDiffAt, Cylinder.jet_snd]
  rfl

theorem jet_D (ha : ContDiff ℝ ∞ A) (p : Pair) :
    jet (D A) p = dd p.1 p.2 (jet A p) := by
  have sm := ha.contDiffAt (x := p)
  delta D
  simp only [pow_two]
  rw [Cylinder.jet_prod contDiffAt_snd
    (contDiffAt_const.sub (contDiffAt_fst.mul (sm.mul sm))), Cylinder.jet_snd, Triangle.jet_diff,
    Cylinder.jet_prod contDiffAt_fst (sm.mul sm), Cylinder.jet_fst, Cylinder.jet_prod sm sm]
  rfl

theorem hess (ha : ContDiff ℝ ∞ A) (p : Pair) (u v : Pair) :
    fderiv ℝ (fun z => fderiv ℝ A z u) p v = fderiv ℝ (fderiv ℝ A) p v u := by
  rw [fderiv_clm_apply ((ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p)
    (differentiableAt_const _)]
  simp

theorem curv_eq (ha : ContDiff ℝ ∞ A) (p : Pair) :
    curv A p = second (jet (T A) p) (jet (D A) p) (normal A p) := by
  have ht : ContDiff ℝ ∞ (T A) := contDiff_snd.mul ha
  have hd : ContDiff ℝ ∞ (D A) :=
    contDiff_snd.mul (contDiff_const.sub (contDiff_fst.mul (ha.pow 2)))
  delta curv second jet dr dt
  simp only [add_apply,smul_apply,smul_eq_mul,hess ht,hess hd]
  congr 1
  ring

theorem symbol_eq (ha : ContDiff ℝ ∞ A) (l : ℝ) (p : Pair) :
    symbol (l,p) (entries A p) = scalar l A p := by
  have he : read (entries A p) = jet A p := rfl
  dsimp only [symbol]
  rw [he,← jet_T ha,← jet_D ha]
  delta scalar
  rw [curv_eq ha]
  rfl

theorem entries_tendsto {f : ℕ → Shape}
    (h : JetTendsto 2 atTop f A (fun _ => p) p) :
    Tendsto (fun n => entries (f n) p) atTop (𝓝 (entries A p)) := by
  have r := h.direction (1,0)
  have q := h.direction (0,1)
  refine tendsto_pi_nhds.mpr ?_
  intro i
  fin_cases i
  · exact h.value
  · exact r.value
  · exact q.value
  · exact (r.direction (1,0)).value
  · exact (r.direction (0,1)).value.add (q.direction (1,0)).value
  · exact (q.direction (0,1)).value

theorem jets_tendsto {f : ℕ → Family} {a : Family} {z : Triple}
    (h : JetTendsto 2 atTop f a (fun _ => z) z) :
    Tendsto (fun n => jets (f n) z) atTop (𝓝 (jets a z)) := by
  have sm : ContDiff ℝ ∞ (fun y : Pair => (z.1,y)) := contDiff_const.prodMk contDiff_id
  exact entries_tendsto (h.comp (JetTendsto.fixed tendsto_const_nhds sm.contDiffAt
    (Eventually.of_forall fun _ => sm.contDiffAt)))


abbrev Args := Triple × Vec
abbrev Data := ℝ × Triple × Triple × Triple × Triple

def operator (x : Data) :=
  let u := x.2.2.1
  let v := x.2.2.2.1
  let w := x.2.2.2.2
  op x.1 x.2.1 ⟨u.1,u.2.1,u.2.2⟩ ⟨v.1,v.2.1,v.2.2⟩ ⟨w.1,w.2.1,w.2.2⟩

def parameters (x : Args) : Data :=
  let r := x.1.2.1
  let q := x.1.2.2
  let u := tt q (read x.2)
  let v := dd r q (read x.2)
  let P := proj r q (x.2 0)
  let n := con u P
  let B := second u v n
  (x.1.1,(r,u.y,v.y),(n.r,n.t,n.Q),(P.r,P.t,P.Q),(B.rr,B.rq,B.qq))

set_option maxHeartbeats 1200000 in
theorem operator_smooth : ContDiff ℝ ∞ operator := by
  delta operator
  dsimp only [op,action,bias,extra,Submission.Lib.CliffordSupport.Quadratic.drift,lap,alongX,alongV,Curv.val,
    Coeff.shift,Coeff.diff,Coeff.pair,Coeff.ax]
  fun_prop

set_option maxHeartbeats 1400000 in
theorem symbol_smooth (x : Args) (hr : 0 ≤ x.1.2.1) :
    ContDiffAt ℝ ∞ (Function.uncurry symbol) x := by
  change ContDiffAt ℝ ∞ (operator ∘ parameters) x
  refine operator_smooth.contDiffAt.comp x ?_
  have hn : 1 + x.1.2.1 * (x.2 0)^2 ≠ 0 := by positivity
  delta parameters
  dsimp only [proj,con,second,tt,dd,read,Cylinder.tAxis,Cylinder.rAxis,Cylinder.prod]
  fun_prop (disch := exact hn)

theorem symbol_continuous (z : Triple) (hr : 0 ≤ z.2.1) : Continuous (symbol z) :=
  continuous_iff_continuousAt.mpr fun v =>
    (symbol_smooth (z,v) hr).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)

theorem entries_add {B : Shape} (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) (p : Pair) :
    entries (A+B) p = entries A p + entries B p := by
  have e : fderiv ℝ (A+B) = fderiv ℝ A + fderiv ℝ B :=
    funext fun y => fderiv_add (ha.differentiable (by simp) y) (hb.differentiable (by simp) y)
  have r : dr (A+B) = dr A + dr B := by delta dr; rw [e]; rfl
  have t : dt (A+B) = dt A + dt B := by delta dt; rw [e]; rfl
  have u := fderiv_add ((dr_smooth ha).differentiable (by simp) p)
    ((dr_smooth hb).differentiable (by simp) p)
  have v := fderiv_add ((dt_smooth ha).differentiable (by simp) p)
    ((dt_smooth hb).differentiable (by simp) p)
  funext i
  dsimp only [entries,jet]
  rw [r,t]
  simp only [dr,dt] at u v ⊢
  fin_cases i <;> simp [u,v,dr,dt]
  ring

theorem entries_smul (ha : ContDiff ℝ ∞ A) (c : ℝ) (p : Pair) :
    entries (c • A) p = c • entries A p := by
  have e : fderiv ℝ (c • A) = c • fderiv ℝ A :=
    funext fun y => fderiv_const_smul (ha.differentiable (by simp) y) c
  have r : dr (c • A) = c • dr A := by delta dr; rw [e]; rfl
  have t : dt (c • A) = c • dt A := by delta dt; rw [e]; rfl
  have u := fderiv_const_smul ((dr_smooth ha).differentiable (by simp) p) c
  have v := fderiv_const_smul ((dt_smooth ha).differentiable (by simp) p) c
  funext i
  dsimp only [entries,jet]
  rw [r,t]
  simp only [dr,dt] at u v ⊢
  fin_cases i <;> simp [u,v,dr,dt]
  ring

theorem slice_smooth {a : Family} (ha : ContDiff ℝ ∞ a) (l : ℝ) :
    ContDiff ℝ ∞ (fun z => a (l,z)) :=
  ha.comp (contDiff_const.prodMk contDiff_id)

theorem jets_add {a b : Family} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (z : Triple) :
    jets (a+b) z = jets a z + jets b z :=
  entries_add (slice_smooth ha z.1) (slice_smooth hb z.1) z.2

def jetMap {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] Family)
    (h : ∀ x, ContDiff ℝ ∞ (B x)) (z : Triple) : E →ₗ[ℝ] Vec where
  toFun x := jets (B x) z
  map_add' x y := by rw [map_add,jets_add (h x) (h y)]
  map_smul' c x := by
    rw [map_smul]
    exact entries_smul (slice_smooth (h x) z.1) c z.2
end Submission.Lib.CliffordNewton
