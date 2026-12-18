import Submission.Obl.Clifford__stripDrivenStep.Interpolation
import Submission.Obl.Clifford__roundDescent.Disk
import Submission.Lib.CliffordEven.Square
import Submission.Lib.CliffordStripDrive

/-! Signed traces descend through the squared lengths of the three blocks. -/

open Set Filter CliffordGaussianReturn Metric
open scoped Topology ContDiff
open Submission.Lib.CliffordRound Submission.Lib.CliffordSobolev
open Submission.Lib.CliffordProfile (Y dot_nonneg)
open Submission.Lib.CliffordElliptic (UJ)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Obl.Clifford__roundDescent
open Submission.Obl.Clifford__triangleScaleInterpolation (square_step node norm_sphere)
open Submission.Obl.Clifford__roundCompactness
open Submission.Lib.CliffordSupport.Quadratic (Pair Triple Shape T)
noncomputable section
set_option autoImplicit false
namespace Submission.Obl.Clifford__stripDrivenStep

variable {k : ℕ}
def left (y : Y) := y 0 ^ 2 + y 1 ^ 2
def right (y : Y) := y 2 ^ 2 + y 3 ^ 2
def coord (p : Pt k) : Pair := (left (foot p) + right (foot p),left (foot p) - right (foot p))
def exch (p : Pt k) : Pt k := Sum.elim (exchange (foot p)) (axial p)
def rev (p : Pair) : Pair := (p.1,-p.2)

theorem sum_lr (y : Y) : left y + right y = dot y y := by
  simp [left,right,dot,Fin.sum_univ_four]; ring

theorem coord_axial {p : Pt k} (hp : p ∈ shell k) :
    dot (axial p) (axial p) = 1 - (coord p).1 := by
  rw [axial_sq hp,coord,sum_lr]

theorem coord_mem {p : Pt k} (hp : p ∈ shell k) : coord p ∈ domain := by
  have h := coord_axial hp
  refine ⟨?_,by linarith [dot_nonneg (axial p)]⟩
  simp only [coord,abs_le,left,right]
  constructor <;> nlinarith

theorem coord_exch (p : Pt k) : coord (exch p) = rev (coord p) := by
  change (right (foot p)+left (foot p),right (foot p)-left (foot p)) = _
  simp [rev,coord,add_comm]

theorem coord_sm : ContDiff ℝ ∞ (coord (k := k)) := by
  unfold coord left right foot
  fun_prop

def Reads (u : Fn k) (V : Shape) : Prop :=
  ∀ p ∈ shell k, u p = T V (coord p)

namespace Trace

def axes (j : Fin k) (x : Triple) : Pt k :=
  meridian j (x.2.2, ![x.1,0,x.2.1,0])

theorem axes_dot (j : Fin k) (x y z : ℝ) :
    dot (axes j (x,y,z)) (axes j (x,y,z)) = x^2+y^2+z^2 := by
  rw [axes,meridian_sq]
  simp [dot,Fin.sum_univ_four,sq]

theorem coord_axes (j : Fin k) (x y z : ℝ) :
    coord (axes j (x,y,z)) = (x^2+y^2,x^2-y^2) := by
  change ((x^2+0^2)+(y^2+0^2),(x^2+0^2)-(y^2+0^2)) = _
  norm_num

theorem onto (hk : 2 ≤ k) {p : Pair} (hp : p ∈ domain) :
    ∃ y ∈ shell k, coord y = p := by
  let j : Fin k := ⟨0,by omega⟩
  let x := √((p.1 + p.2)/2)
  let y := √((p.1 - p.2)/2)
  let z := √(1-p.1)
  have hx : x^2 = (p.1+p.2)/2 := Real.sq_sqrt (by linarith [abs_le.mp hp.1])
  have hy : y^2 = (p.1-p.2)/2 := Real.sq_sqrt (by linarith [abs_le.mp hp.1])
  have hz : z^2 = 1-p.1 := Real.sq_sqrt (by linarith [hp.2])
  refine ⟨axes j (x,y,z),?_,?_⟩
  · change dot _ _ = 1
    rw [axes_dot,hx,hy,hz]; ring
  rw [coord_axes,hx,hy]
  ext <;> dsimp <;> ring

def slice (j : Fin k) (u : Fn k) (x : Box) :=
  Borel.spatialCutoff 1 x * Angular.extend Angular.cutoff u (Real.sqrt (3/2) • axes j x.2)

theorem line_sm (j : Fin k) :
    ContDiff ℝ ∞ (fun x : Box => Real.sqrt (3/2) • axes j x.2) := by
  apply (line_smooth j).comp (f := fun x : Box => (x.2.2.2, ![x.2.1,0,x.2.2.1,0]))
  apply contDiff_snd.snd.snd.prodMk
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem agree {p : Pt k} (hp : p ∈ shell k) {x y z : ℝ} (j : Fin k)
    (hx : x^2 = left (foot p)) (hy : y^2 = right (foot p)) (hz : z^2 = 1 - (coord p).1)
    {u : Fn k} (hu : Signed u) : slice j u (0,x,y,z) = u p := by
  have h : x^2+y^2+z^2 = 1 := by rw [hx,hy,hz,coord]; dsimp; ring
  have hm : axes j (x,y,z) ∈ shell k := (axes_dot ..).trans h
  have hw : ‖((0:ℝ),x,y,z)‖ < (↑(1:ℕ) : ℝ) + 1 := by
    rw [Prod.norm_def,norm_zero,Nat.cast_one]
    exact max_lt (by norm_num) ((norm_sphere h).trans_lt (by norm_num))
  rw [slice,(Borel.spatialCutoff_eventually_one 1 hw).self_of_nhds,one_mul,Angular.rescale hm]
  apply hu.1 _ hm _ hp
  · exact ⟨by change x^2+0^2 = left (foot p); simp [hx],
      by change y^2+0^2 = right (foot p); simp [hy],rfl⟩
  rw [coord_axial hm,coord_axial hp,coord_axes,hx,hy]; rfl

theorem factor {g : Box → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin k) :
    ∃ V : ℝ × Pair → ℝ, ContDiff ℝ ∞ V ∧ (∀ t r q, V (t,r,-q) = V (t,r,q)) ∧
      ∀ (t : ℝ) (u : Fn k), Signed u → (∀ x, g (t,x) = slice j u (0,x)) →
        Reads u (fun z => V (t,z)) := by
  obtain ⟨a,ha,ea⟩ := square_step hg
  obtain ⟨b,hb,eb⟩ := square_step ha
  obtain ⟨c,hc,ec⟩ := square_step hb
  let f := fun z : ℝ × Pair => c (z.1,(z.2.1+z.2.2)/2,(z.2.1-z.2.2)/2,1-z.2.1)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  let d := fun z : Triple => f (z.2.1,z.2.2,z.1) - f (z.2.1,z.2.2,-z.1)
  obtain ⟨v,hv,ev⟩ := Submission.Lib.CliffordEven.Seeley.divide_axis
    (show ContDiff ℝ ∞ d by unfold d; fun_prop) (by simp [d])
  refine ⟨fun z => (v (z.2.2,z.1,z.2.1)+v (-z.2.2,z.1,z.2.1))/2,by fun_prop,
    fun t r q => by simp [add_comm],?_⟩
  intro t u hu h
  have val (p : Pt k) (hp : p ∈ shell k) : f (t,coord p) = u p := by
    let l := left (foot p)
    let r := right (foot p)
    have hl : (√l)^2 = l := Real.sq_sqrt (by unfold l left; positivity)
    have hr : (√r)^2 = r := Real.sq_sqrt (by unfold r right; positivity)
    have hz : (√(1-(l+r)))^2 = 1-(l+r) :=
      Real.sq_sqrt (sub_nonneg.mpr (coord_mem hp).2)
    have a' (y z) (hy : y^2 = r) (hz : z^2 = 1-(l+r)) : a (t,y,z,l) = u p := by
      rw [← hl,ea,h,h,agree hp j hl hy hz hu,agree hp j ((neg_sq _).trans hl) hy hz hu]
      ring
    have b' (z) (hz : z^2 = 1-(l+r)) : b (t,z,l,r) = u p := by
      rw [← hr,eb,a' _ _ hr hz,a' _ _ ((neg_sq _).trans hr) hz]
      ring
    change c (t, (l+r+(l-r))/2,(l+r-(l-r))/2,1-(l+r)) = _
    rw [show (l+r+(l-r))/2=l by ring,show (l+r-(l-r))/2=r by ring,← hz,ec,
      b' _ hz,b' _ ((neg_sq _).trans hz)]
    ring
  intro p hp
  have hn := val (exch p) (exchange_shell p hp)
  rw [coord_exch,show u (exch p) = -u p from hu.2 p hp] at hn
  have h₁ := ev ((coord p).2,t,(coord p).1)
  have h₂ := ev (-(coord p).2,t,(coord p).1)
  simp only [d,smul_eq_mul,neg_neg,Prod.mk.eta,val p hp,← show rev (coord p) =
    ((coord p).1,-(coord p).2) from rfl,hn] at h₁ h₂
  dsimp only [T]
  linear_combination -h₁/4 + h₂/4

theorem single (hk : 2 ≤ k) {u : Fn k} (hu : Smooth u) (hs : Signed u) :
    ∃ V, Amplitude V ∧ Reads u V := by
  let j : Fin k := ⟨0,by omega⟩
  have h : ContDiff ℝ ∞ (slice j u) := (Borel.spatialCutoff_contDiff 1).mul
    ((Angular.cutoff_weight.extend hu).diff.comp (line_sm j))
  obtain ⟨V,hV,he,hv⟩ := factor (g := fun z => slice j u (0,z.2))
    (h.comp (contDiff_const.prodMk contDiff_snd)) j
  exact ⟨_,⟨hV.comp (contDiff_const.prodMk contDiff_id),he 0⟩,hv 0 u hs (fun _ => rfl)⟩

theorem family (hk : 2 ≤ k) {U : ℕ → Fn k} {M : ℕ → ℝ}
    (hu : ∀ i, UnitBall (U i)) (he : ∀ i, Energy M (U i)) :
    ∃ (V : ℝ × Pair → ℝ) (m : ℕ → ℕ), ContDiff ℝ ∞ V ∧
      (∀ t r q, V (t,r,-q) = V (t,r,q)) ∧ Tendsto m atTop atTop ∧
      ∀ i, Reads (U (m i)) (fun z => V (node i,z)) := by
  let j : Fin k := ⟨0,by omega⟩
  let L := fun x : Box => Real.sqrt (3/2) • axes j x.2
  let f i := slice j (U i)
  have hs i : ContDiff ℝ ∞ (f i) := (Borel.spatialCutoff_contDiff 1).mul
    ((Angular.cutoff_weight.extend (hu i).1).diff.comp (line_sm j))
  have hK : IsCompact (closedBall (0 : Box) 3) := isCompact_closedBall _ _
  have hb (n) : UJ (closedBall 0 3) n f := by
    have hL : ContDiff ℝ ∞ L := line_sm j
    exact (UJ.fixed ℕ n hK (p := Borel.spatialCutoff 1)
      (fun _ _ => (Borel.spatialCutoff_contDiff _).contDiffAt)).mul
      ((UJ.fixed ℕ n hK (p := L) (fun _ _ => hL.contDiffAt)).comp
        (extensionBounds (hK.image hL.continuous) (fun i => (hu i).1) he n Angular.cutoff_weight [])
        (fun _ _ hx => mem_image_of_mem _ hx))
  have hz (i) (x : Box) (hx : 3 ≤ ‖x‖) : f i x = 0 :=
    mul_eq_zero_of_left (Borel.spatialCutoff_zero 1 (by norm_num; exact hx)) _
  obtain ⟨g,m,hg,hm,he'⟩ := interpolate hs hb
    (fun i x h => hz i x (h.trans (by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _)))
    (fun i x h => hz i x h.le)
  obtain ⟨V,hV,he,hv⟩ := factor hg j
  exact ⟨V,m,hV,he,hm,fun i => hv _ _ (hu _).2.1 (he' i)⟩

end Trace
end Submission.Obl.Clifford__stripDrivenStep
