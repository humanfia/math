import Submission.Obl.Clifford__stripRegularity.Symbol
import Submission.Lib.CliffordStripTrials

/-! Transfer formulas that only depend on the two-jet. -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Submission.Lib.CliffordAngular.Angular

structure Two (x : E) (f g : E → F) : Prop where
  left : ContDiffAt ℝ 2 f x
  right : ContDiffAt ℝ 2 g x
  val : f x = g x
  d : fderiv ℝ f x = fderiv ℝ g x
  d2 : fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x

variable {x : E} {f g : E → F} {u v : E → ℝ}

theorem approx2 (h : ContDiffAt ℝ 2 u x) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ Two x u v := by
  let L := fderiv ℝ u x
  let B := dd u x
  let v := fun y => u x + L (y-x) + (1/2:ℝ)* B (y-x) (y-x)
  have hv : ContDiff ℝ ∞ v := by unfold v; fun_prop
  have hd : fderiv ℝ v = fun y => L + B (y-x) := by
    ext y w
    have ha := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
    have hb := (B.hasFDerivAt.comp y ha).clm_apply ha
    have hh := ((L.hasFDerivAt.comp y ha).const_add (u x)).add (hb.const_mul (1/2))
    rw [show fderiv ℝ v y = _ from hh.fderiv]
    simp only [add_apply,ContinuousLinearMap.comp_apply,smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,id,Function.comp_apply]
    have he : B w (y-x) = B (y-x) w := (h.isSymmSndFDerivAt (by simp)).eq _ _
    rw [he]
    ring
  refine ⟨v,hv,h,hv.contDiffAt.of_le (by simp),by simp [v],by simp [hd,L],?_⟩
  simp only [hd,map_sub,fderiv_const_add,fderiv_sub_const,ContinuousLinearMap.fderiv]
  rfl

theorem Two.refl (h : ContDiffAt ℝ 2 f x) : Two x f f := ⟨h,h,rfl,rfl,rfl⟩

theorem Two.congr {v : E → F} (h : Two x f g) (he : f =ᶠ[𝓝 x] v) : Two x v g :=
  ⟨h.left.congr_of_eventuallyEq he.symm,h.right,he.eq_of_nhds.symm.trans h.val,
    he.fderiv_eq.symm.trans h.d,he.fderiv.fderiv_eq.symm.trans h.d2⟩

theorem d_eval (h : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (dir f w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [f_dir h]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

theorem Two.prod {a b : E → G} (h : Two x f g) (ha : Two x a b) :
    Two x (fun y => (f y,a y)) (fun y => (g y,b y)) := by
  have p {f : E → F} {a : E → G} (hf : ContDiffAt ℝ 2 f x) (ha : ContDiffAt ℝ 2 a x) :
      fderiv ℝ (fun y => (f y,a y)) =ᶠ[𝓝 x]
        fun y => (fderiv ℝ f y).prod (fderiv ℝ a y) := by
    filter_upwards [hf.eventually (by decide),ha.eventually (by decide)] with y h1 h2
    exact ((h1.differentiableAt (by decide)).hasFDerivAt.prodMk
      (h2.differentiableAt (by decide)).hasFDerivAt).fderiv
  refine ⟨h.left.prodMk ha.left,h.right.prodMk ha.right,Prod.ext h.val ha.val,?_,?_⟩
  · rw [(p h.left ha.left).eq_of_nhds,(p h.right ha.right).eq_of_nhds,h.d,ha.d]
  · have q {f : E → F} {a : E → G} (hf : ContDiffAt ℝ 2 f x) (ha : ContDiffAt ℝ 2 a x)
        (v w : E) :
        fderiv ℝ (fderiv ℝ (fun y => (f y,a y))) x v w =
          (fderiv ℝ (fderiv ℝ f) x v w,fderiv ℝ (fderiv ℝ a) x v w) := by
      have he : dir (fun y => (f y,a y)) w =ᶠ[𝓝 x] fun y => (dir f w y,dir a w y) :=
        (p hf ha).mono fun _ h => DFunLike.congr_fun h w
      have h1 := (dir_cd (n := 1) hf w).differentiableAt (by decide)
      have h2 := (dir_cd (n := 1) ha w).differentiableAt (by decide)
      rw [← d_eval (hf.prodMk ha),he.fderiv_eq,(h1.hasFDerivAt.prodMk h2.hasFDerivAt).fderiv,
        ContinuousLinearMap.prod_apply,d_eval hf,d_eval ha]
    ext v w : 2
    rw [q h.left ha.left,q h.right ha.right,h.d2,ha.d2]

theorem second_comp {a : F → G} (hf : ContDiffAt ℝ 2 f x) (ha : ContDiffAt ℝ 2 a (f x))
    (v w : E) :
    fderiv ℝ (fderiv ℝ (a ∘ f)) x v w =
      fderiv ℝ a (f x) (fderiv ℝ (fderiv ℝ f) x v w) +
      fderiv ℝ (fderiv ℝ a) (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have he : dir (a ∘ f) w =ᶠ[𝓝 x] fun y => fderiv ℝ a (f y) (dir f w y) := by
    filter_upwards [hf.eventually (by decide),hf.continuousAt.eventually
      (ha.eventually (by decide))] with y h1 h2
    unfold dir
    rw [fderiv_comp y (h2.differentiableAt (by decide)) (h1.differentiableAt (by decide))]
    rfl
  have h1 := ((ha.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.comp x (hf.differentiableAt (by decide)).hasFDerivAt
  have h2 := (dir_cd (n := 1) hf w).differentiableAt (by decide)
  rw [← d_eval (ha.comp x hf),he.fderiv_eq,
    show fderiv ℝ (fun y => fderiv ℝ a (f y) (dir f w y)) x = _
      from (h1.clm_apply h2.hasFDerivAt).fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,Function.comp_apply,
    ContinuousLinearMap.flip_apply,d_eval hf,dir]

theorem Two.comp {a b : F → G} (h : Two x f g) (ha : Two (f x) a b) :
    Two x (a ∘ f) (b ∘ g) := by
  have hb := ha.right
  rw [h.val] at hb
  refine ⟨ha.left.comp _ h.left,hb.comp _ h.right,ha.val.trans (congrArg b h.val),?_,?_⟩
  · rw [fderiv_comp x (ha.left.differentiableAt (by decide))
        (h.left.differentiableAt (by decide)),
      fderiv_comp x (hb.differentiableAt (by decide)) (h.right.differentiableAt (by decide)),
      ha.d,h.val,h.d]
  · ext v w
    rw [second_comp h.left ha.left,second_comp h.right hb,ha.d,ha.d2,h.val,h.d,h.d2]

theorem Two.mul {a b : E → ℝ} (h : Two x u v) (h' : Two x a b) :
    Two x (fun y => u y * a y) (fun y => v y * b y) :=
  (h.prod h').comp (Two.refl (f := fun p : ℝ × ℝ => p.1*p.2) (by fun_prop))

theorem Two.jet_eq {p : ℝ × ℝ} {A B : Function2} (h : Two p A B) :
    jet A p = jet B p := by
  have he (v w : ℝ × ℝ) : fderiv ℝ (dir A v) p w = fderiv ℝ (dir B v) p w := by
    rw [d_eval h.left,d_eval h.right,h.d2]
  simp only [jet,show dr A = dir A (1,0) from rfl,show dr B = dir B (1,0) from rfl,
    show dt A = dir A (0,1) from rfl,show dt B = dir B (0,1) from rfl,h.val]
  unfold dr dt
  simp only [he]
  unfold dir
  rw [h.d]

end Submission.Obl.Clifford__stripRegularity
