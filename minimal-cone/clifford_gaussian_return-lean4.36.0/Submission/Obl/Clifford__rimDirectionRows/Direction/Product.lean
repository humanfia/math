import Submission.Lib.CliffordRimJets
import Submission.Lib.CliffordStationary.Multiplier

/-! # Product estimates for arbitrary coordinate words -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordSamples
open Submission.Lib.CliffordJacobi (dir dir_dir dir_smooth commute)
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__rimDirectionRows.Direction
open Submission.Lib
variable {L : Law} {V W f g : Profile} {o p : Point} {l t e B M K : ℝ}
  {n : ℕ} {w : Word}

def Smooth (f : Profile) (p : Point) := ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y

def part (i : Index) (f : Profile) := dir (basis i) f

theorem Smooth.part (hf : Smooth f p) (i : Index) : Smooth (part i f) p :=
  hf.mono fun _ h => dir_smooth h _

theorem Smooth.mul (hf : Smooth f p) (hg : Smooth g p) : Smooth (f * g) p :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

theorem Smooth.add (hf : Smooth f p) (hg : Smooth g p) : Smooth (f + g) p :=
  (hf.and hg).mono fun _ h => h.1.add h.2

theorem Smooth.word (hf : Smooth f p) (w : Word) : Smooth (partials f w) p := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact ih.part i

theorem Smooth.sum {α : Type} [Fintype α] {F : α → Profile}
    (hf : ∀ i, Smooth (F i) p) : Smooth (fun y => ∑ i, F i y) p :=
  (eventually_all.mpr hf).mono fun _ h => ContDiffAt.sum fun i _ => h i

theorem equiv_part (h : f =ᶠ[𝓝 p] g) (i : Index) : part i f =ᶠ[𝓝 p] part i g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ he => DFunLike.congr_fun he _

theorem equiv_word (h : f =ᶠ[𝓝 p] g) (w : Word) : partials f w =ᶠ[𝓝 p] partials g w := by
  induction w with
  | nil => exact h
  | cons i w ih => exact equiv_part ih i

theorem turn (hf : Smooth f p) (i : Index) (w : Word) :
    partials (part i f) w =ᶠ[𝓝 p] partials f (i :: w) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    exact (equiv_part ih j).trans ((hf.word w).mono fun _ h => commute h _ _)

theorem dir_sum {α : Type} [Fintype α] {F : α → Profile}
    (hf : ∀ i, Smooth (F i) p) (w : Word) :
    partials (fun y => ∑ i, F i y) w =ᶠ[𝓝 p] (fun y => ∑ i, partials (F i) w y) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hs : ∀ᶠ y in 𝓝 p, ∀ i, DifferentiableAt ℝ (partials (F i) w) y :=
      eventually_all.mpr fun i => ((hf i).word w).mono fun _ h => h.differentiableAt (by simp)
    apply (equiv_part ih j).trans
    filter_upwards [hs] with y hy
    change fderiv ℝ (fun z => ∑ i, partials (F i) w z) y (basis j) = _
    rw [fderiv_fun_sum (fun i _ => hy i),sum_apply]
    rfl

theorem word_add (hf : Smooth f p) (hg : Smooth g p) (w : Word) :
    partials (f + g) w =ᶠ[𝓝 p] partials f w + partials g w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    apply (equiv_part ih i).trans
    filter_upwards [hf.word w,hg.word w] with y hy hy'
    exact DFunLike.congr_fun (fderiv_add (hy.differentiableAt (by simp))
      (hy'.differentiableAt (by simp))) (basis i)

theorem leibniz (hf : Smooth f p) (hg : Smooth g p) (i : Index) (w : Word) :
    partials (f * g) (i :: w) p =
      partials (part i f * g) w p + partials (f * part i g) w p := by
  have he : part i (f * g) =ᶠ[𝓝 p] part i f * g + f * part i g := by
    filter_upwards [hf,hg] with y hy hy'
    change dir (basis i) (f * g) y = dir (basis i) f y * g y + f y * dir (basis i) g y
    rw [CliffordStationary.dir_mul (hy.differentiableAt (by simp))
      (hy'.differentiableAt (by simp)),add_comm,mul_comm (g y)]
  exact ((turn (hf.mul hg) i w).symm.trans ((equiv_word he w).trans
    (word_add ((hf.part i).mul hg) (hf.mul (hg.part i)) w))).eq_of_nhds

def Small (f : Profile) (p : Point) (n : ℕ) (d : ℕ) (B : ℝ) :=
  ∀ w : Word, w.length + d ≤ n → |partials f w p| ≤ B

theorem Small.part {d : ℕ} (h : Small f p (n+1) d B) (hf : Smooth f p) (i : Index) :
    Small (part i f) p n d B := by
  intro w hw
  rw [(turn hf i w).eq_of_nhds]
  exact h _ (by simp; omega)

theorem Small.prev {d : ℕ} (h : Small f p (n+1) (d+1) B) : Small f p n d B :=
  fun w hw => h w (by omega)

theorem Small.down {d : ℕ} (h : Small f p (n+1) d B) : Small f p n d B :=
  fun w hw => h w (by omega)

def err (w : Word) (B M : ℝ) := 2 ^ w.length * (B * M)

theorem step (i : Index) (w : Word) {a b : ℝ} (ha : |a| ≤ err w B M) (hb : |b| ≤ err w B M) :
    |a + b| ≤ err (i :: w) B M := by
  apply (abs_add_le ..).trans
  apply (add_le_add ha hb).trans
  exact le_of_eq (by rw [err,err,List.length_cons,pow_succ]; ring)

theorem product (hf : Smooth f p) (hg : Smooth g p)
    (ha : Small f p w.length 0 B) (hb : Small g p w.length 0 M) :
    |partials (f * g) w p| ≤ err w B M := by
  induction w generalizing f g with
  | nil =>
    change |f p * g p| ≤ 2 ^ 0 * (B * M)
    rw [pow_zero,one_mul,abs_mul]
    exact mul_le_mul (ha [] le_rfl) (hb [] le_rfl) (abs_nonneg _) ((abs_nonneg _).trans (ha [] le_rfl))
  | cons i w ih =>
    rw [leibniz hf hg]
    exact step i w (ih (hf.part i) hg (ha.part hf i) hb.down)
      (ih hf (hg.part i) ha.down (hb.part hg i))

theorem once (hf : Smooth f p) (hg : Smooth g p) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (ha : Small f p w.length 0 B) (hb : Small g p w.length 1 M) :
    |partials (f * g) w p - f p * partials g w p| ≤ err w B M := by
  induction w generalizing g with
  | nil => change |f p * g p - f p * g p| ≤ _; rw [sub_self,abs_zero]; unfold err; positivity
  | cons i w ih =>
    rw [leibniz hf hg,add_sub_assoc,← (turn hg i w).eq_of_nhds]
    exact step i w (product (hf.part i) hg (ha.part hf i) hb.prev)
      (ih (hg.part i) ha.down (hb.part hg i))


def first (f g : Profile) (w : Word) (p : Point) :=
  ∑ k : Fin w.length, part (w.get k) f p * partials g (w.eraseIdx k.val) p

theorem first_cons (hg : Smooth g p) (f : Profile) (i : Index) (w : Word) :
    first f g (i :: w) p = part i f p * partials g w p + first f (part i g) w p := by
  unfold first
  erw [Fin.sum_univ_succ (n := w.length)]
  refine congrArg₂ (· + ·) rfl ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [(turn hg i _).eq_of_nhds]
  rfl

theorem twice (hf : Smooth f p) (hg : Smooth g p) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (ha : Small f p w.length 0 B) (hb : Small g p w.length 2 M) :
    |partials (f * g) w p - f p * partials g w p - first f g w p| ≤ err w B M := by
  induction w generalizing g with
  | nil =>
    change |f p * g p - f p * g p - first f g [] p| ≤ _
    have he : first f g [] p = 0 := by simp [first]
    rw [sub_self,he,sub_zero,abs_zero]; unfold err; positivity
  | cons i w ih =>
    rw [leibniz hf hg,first_cons hg,← (turn hg i w).eq_of_nhds]
    have h := step i w (once (hf.part i) hg hB hM (ha.part hf i) hb.prev)
      (ih (hg.part i) ha.down (hb.part hg i))
    convert h using 2
    ring

end Submission.Obl.Clifford__rimDirectionRows.Direction
