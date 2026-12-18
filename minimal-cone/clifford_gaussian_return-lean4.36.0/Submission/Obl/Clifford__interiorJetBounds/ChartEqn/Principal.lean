import Submission.Lib.CliffordElliptic
import Submission.Lib.CliffordInterior
import Submission.Lib.CliffordJacobi.Linear

/-! The principal part of the profile equation as a sum of tangential squares. -/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordElliptic Submission.Lib.CliffordInterior
open Submission.Lib.CliffordJacobi (space timeDir dir dir_smooth dir_dir)
noncomputable section
namespace Submission.Obl.Clifford__interiorJetBounds.ChartEqn

abbrev Ind := Option (Fin 5)
def e : Ind → Point
  | some i => space i
  | none => timeDir
def μ (l : ℝ) (p : Point) : Ind → ℝ
  | some _ => 1
  | none => 4*l*p.2

def tang (D : Dual Point) (i j : Ind) : Point :=
  D (e i) • e j - D (e j) • e i

def paired (l : ℝ) (p : Point) (D : Dual Point) (B : Hess Point) :=
  (2:ℝ)⁻¹ * ∑ i, ∑ j, μ l p i * μ l p j * B (tang D i j) (tang D i j)

def nSq (l : ℝ) (p : Point) (D : Dual Point) := ∑ i, μ l p i * (D (e i))^2
def vel (l : ℝ) (p : Point) (D : Dual Point) := ∑ i, (μ l p i * D (e i)) • e i
def trB (l : ℝ) (p : Point) (B : Hess Point) := ∑ i, μ l p i * B (e i) (e i)

theorem paired_eq (l : ℝ) (p : Point) (D : Dual Point) (B : Hess Point) :
    paired l p D B = nSq l p D * trB l p B - B (vel l p D) (vel l p D) := by
  let T := fun i j => (μ l p i * (D (e i))^2) * (μ l p j * B (e j) (e j)) -
    (μ l p i * D (e i)) * ((μ l p j * D (e j)) * B (e i) (e j))
  have h (i j) : μ l p i * μ l p j * B (tang D i j) (tang D i j) = T i j + T j i := by
    simp only [tang,T,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    ring
  have ht : ∑ i, ∑ j, T i j = nSq l p D * trB l p B - B (vel l p D) (vel l p D) := by
    simp only [T,nSq,trB,vel,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
      Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    apply congrArg₂ (· - ·)
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]; simp only [mul_left_comm]
  rw [← ht]
  unfold paired
  simp only [h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => T j i)]
  ring

def rest (l : ℝ) (p : Point) (D : Dual Point) :=
  nSq l p D * (2*(1+l)*D timeDir) - 4*l*p.2*D timeDir * (2*l*(D timeDir)^2)

theorem expand_x (x : X) : (x,(0:ℝ)) = ∑ i, x i • space i := by
  apply Prod.ext
  · ext j
    delta space axis
    simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
  · simp [space,Prod.snd_sum]

theorem vel_eq (l : ℝ) (p : Point) (H : Profile) :
    vel l p (fderiv ℝ H p) = velocity l H p := by
  rw [vel,Fintype.sum_option]
  simp only [e,μ,one_mul]
  change _ + (∑ i, gx H p i • space i) = _
  rw [← expand_x]
  delta velocity ds timeDir
  simp [Prod.smul_mk,Prod.mk_add_mk]

theorem nSq_eq (l : ℝ) (p : Point) (H : Profile) :
    nSq l p (fderiv ℝ H p) = normalSq l H p := by
  rw [nSq,Fintype.sum_option]
  delta normalSq gx ds
  simp only [e,μ,one_mul,dot_def,space,timeDir,pow_two,add_comm]

theorem hd_space {H : Profile} {p : Point} (hh : ContDiffAt ℝ ∞ H p) (v : Point) (i : Fin 5) :
    fderiv ℝ (gx H) p v i = dd H p v (space i) := by
  have hd (j : Fin 5) : DifferentiableAt ℝ (dir (space j) H) p :=
    (dir_smooth hh _).differentiableAt (by simp)
  change fderiv ℝ (fun q j => dir (space j) H q) p v i = _
  rw [fderiv_pi hd,ContinuousLinearMap.pi_apply]
  exact dir_dir hh v (space i)

theorem hd_time {H : Profile} {p : Point} (hh : ContDiffAt ℝ ∞ H p) (v : Point) :
    fderiv ℝ (ds H) p v = dd H p v timeDir := dir_dir hh _ _

theorem equation_parts {H : Profile} {p : Point} (hh : ContDiffAt ℝ ∞ H p) (l : ℝ) :
    equation l H p = paired l p (fderiv ℝ H p) (dd H p) + rest l p (fderiv ℝ H p) := by
  have h (v : Point) : dd H p v (velocity l H p) =
      dot (gx H p) (fderiv ℝ (gx H) p v) + (4*l*p.2*ds H p) * fderiv ℝ (ds H) p v := by
    have he : velocity l H p =
        (gx H p,0) + (4*l*p.2*ds H p) • timeDir := by
      delta velocity timeDir
      simp [Prod.smul_mk,Prod.mk_add_mk]
    rw [he,expand_x,map_add,map_sum,map_smul,smul_eq_mul,hd_time hh,dot_def]
    simp only [map_smul,smul_eq_mul,hd_space hh]
  rw [paired_eq,rest,nSq_eq,vel_eq,h,trB,Fintype.sum_option]
  unfold equation normalTerm traceTerm
  simp only [e,μ,one_mul,hd_space hh,hd_time hh]
  change normalSq l H p * ((∑ i, dd H p (space i) (space i)) +
    (2*(1+l)*ds H p+4*l*p.2*dd H p timeDir timeDir)) -
    (dot (gx H p) (fderiv ℝ (gx H) p (velocity l H p)) +
    4*l*p.2*ds H p*(dd H p (velocity l H p) timeDir + 2*l*ds H p^2)) =
    _ + (normalSq l H p * (2*(1+l)*ds H p) - 4*l*p.2*ds H p*(2*l*ds H p^2))
  ring

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def quad (v : E) : Symb E :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Dual E) v)

theorem quad_sm [FiniteDimensional ℝ E] : ContDiff ℝ ∞ (quad (E := E)) := by
  apply contDiff_clm_apply_iff.mpr
  intro B
  change ContDiff ℝ ∞ (fun v : E => B v v)
  exact B.contDiff.clm_apply contDiff_id

def principal (l : ℝ) (p : Point) (D : Dual Point) (L : Point →L[ℝ] E) : Symb E :=
  (2:ℝ)⁻¹ • ∑ i, ∑ j, (μ l p i * μ l p j) • quad (L (tang D i j))

theorem principal_apply (l : ℝ) (p : Point) (D : Dual Point)
    (L : Point →L[ℝ] E) (B : Hess E) :
    principal l p D L B = (2:ℝ)⁻¹ * ∑ i, ∑ j, μ l p i * μ l p j *
      B (L (tang D i j)) (L (tang D i j)) := by
  simp only [principal,sum_apply,smul_apply,smul_eq_mul]
  rfl

theorem principal_ell {l : ℝ} {p : Point} {D : Dual Point} {L : Point →L[ℝ] E}
    (hl : 0 ≤ l) (hp : 0 ≤ p.2) (hs : Function.Surjective (fun x : X => L (x,0)))
    (hv : ∃ v : X, D (v,0) = 1 ∧ L (v,0) = 0) :
    Ell (principal l p D L) := by
  have hμ (i : Ind) : 0 ≤ μ l p i := by cases i <;> simp only [μ] <;> positivity
  constructor
  · intro B hB
    rw [principal_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun i _ =>
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hμ _) (hμ _)) (hB _))
  intro z hz
  have hex : ∃ i j : Fin 5, z (L (tang D (some i) (some j))) ≠ 0 := by
    by_contra! he
    obtain ⟨v,hv,hv'⟩ := hv
    have h (j : Fin 5) : z (L (space j)) = 0 := by
      have he' : ∑ i, v i * z (L (tang D (some i) (some j))) = 0 := by simp [he]
      have hv₁ : ∑ i, v i * D (space i) = 1 := by
        simpa only [expand_x v,map_sum,map_smul,smul_eq_mul] using hv
      have hv₂ : ∑ i, v i * z (L (space i)) = 0 := by
        have h := congrArg z hv'
        simpa only [expand_x v,map_sum,map_smul,smul_eq_mul,map_zero] using h
      simpa only [tang,e,map_sub,map_smul,smul_eq_mul,mul_sub,
        ← mul_assoc,Finset.sum_sub_distrib,← Finset.sum_mul,hv₁,one_mul,
        show ∀ i, v i * D (space j) * z (L (space i)) =
          v i * z (L (space i)) * D (space j) from fun i => by ring,hv₂,zero_mul,sub_zero] using he'
    apply hz
    ext w
    obtain ⟨x,hx⟩ := hs w
    change L (x,0) = w at hx
    rw [← hx,expand_x]
    simp only [map_sum,map_smul,h,smul_zero,Finset.sum_const_zero,zero_apply]
  obtain ⟨i,j,hij⟩ := hex
  rw [principal_apply]
  simp only [ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,← sq]
  refine mul_pos (by norm_num) (Finset.sum_pos'
    (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hμ _) (hμ _)) (sq_nonneg _))
    ⟨some i,Finset.mem_univ _, Finset.sum_pos'
      (fun j _ => mul_nonneg (mul_nonneg (hμ _) (hμ _)) (sq_nonneg _))
      ⟨some j,Finset.mem_univ _,?_⟩⟩)
  simpa [μ] using sq_pos_of_ne_zero hij

variable {x : F} {l : F → ℝ} {p : F → Point} {D : F → Dual Point}
  {L : F → Point →L[ℝ] E}

theorem μ_sm (hl : ContDiffAt ℝ ∞ l x) (hp : ContDiffAt ℝ ∞ p x) (i : Ind) :
    ContDiffAt ℝ ∞ (fun y => μ (l y) (p y) i) x := by
  cases i <;> simp only [μ] <;> fun_prop

theorem tang_sm (hD : ContDiffAt ℝ ∞ D x) (i j : Ind) :
    ContDiffAt ℝ ∞ (fun y => tang (D y) i j) x := by unfold tang; fun_prop

theorem principal_sm [FiniteDimensional ℝ E] (hl : ContDiffAt ℝ ∞ l x) (hp : ContDiffAt ℝ ∞ p x)
    (hD : ContDiffAt ℝ ∞ D x) (hL : ContDiffAt ℝ ∞ L x) :
    ContDiffAt ℝ ∞ (fun y => principal (l y) (p y) (D y) (L y)) x := by
  unfold principal
  apply ContDiffAt.const_smul
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((μ_sm hl hp i).mul (μ_sm hl hp j)).smul
      (quad_sm.contDiffAt.comp _ (hL.clm_apply (tang_sm hD i j)))

theorem rest_sm (hl : ContDiffAt ℝ ∞ l x) (hp : ContDiffAt ℝ ∞ p x)
    (hD : ContDiffAt ℝ ∞ D x) :
    ContDiffAt ℝ ∞ (fun y => rest (l y) (p y) (D y)) x := by
  have h : ContDiffAt ℝ ∞ (fun y => nSq (l y) (p y) (D y)) x :=
    ContDiffAt.sum fun i _ => (μ_sm hl hp i).mul
      ((hD.clm_apply (contDiffAt_const (c := e i))).pow 2)
  unfold rest
  fun_prop

theorem paired_sm {B : F → Hess Point} (hl : ContDiffAt ℝ ∞ l x)
    (hp : ContDiffAt ℝ ∞ p x) (hD : ContDiffAt ℝ ∞ D x)
    (hB : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (fun y => paired (l y) (p y) (D y) (B y)) x := by
  unfold paired
  exact contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((μ_sm hl hp i).mul (μ_sm hl hp j)).mul
      ((hB.clm_apply (tang_sm hD i j)).clm_apply (tang_sm hD i j)))

end Submission.Obl.Clifford__interiorJetBounds.ChartEqn
