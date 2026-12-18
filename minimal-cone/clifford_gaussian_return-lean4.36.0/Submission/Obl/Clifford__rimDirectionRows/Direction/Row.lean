import Submission.Obl.Clifford__rimDirectionRows.Direction.Product

/-! # Rows of the differentiated linear equation -/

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

abbrev side := {z : Point | 0 ≤ z.2}

theorem word_zero (hf : Smooth f p) (hp : p ∈ side)
    (h : ∀ᶠ y in 𝓝[side] p, f y = 0) (w : Word) : partials f w p = 0 := by
  have hd : UniqueDiffOn ℝ side := by
    rw [show side = (Set.univ : Set X) ×ˢ Ici (0:ℝ) from by ext; simp [side]]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)
  suffices he : ∀ᶠ y in 𝓝[side] p, partials f w y = 0 from
    (show partials f w =ᶠ[𝓝[side] p] fun _ => 0 from he).eq_of_nhdsWithin hp
  induction w with
  | nil => exact h
  | cons i w ih =>
    have he : partials f w =ᶠ[𝓝[side] p] fun _ => 0 := ih
    filter_upwards [he.fderivWithin (𝕜 := ℝ),self_mem_nhdsWithin,
      (hf.word w).filter_mono nhdsWithin_le_nhds] with y hy hs hh
    have hc : DifferentiableAt ℝ (fun _ : Point => (0:ℝ)) y := by fun_prop
    rw [(hh.differentiableAt (by simp)).fderivWithin (hd y hs),
      hc.fderivWithin (hd y hs)] at hy
    change fderiv ℝ (partials f w) y (basis i) = _
    rw [hy]
    simp

def lin (a : Index → Index → Profile) (b : Index → Profile) (c W : Profile) : Profile :=
  (fun y => ∑ i, ∑ j, (a i j * part i (part j W)) y) +
    (fun y => ∑ i, (b i * part i W) y) + c * W

structure Good (f : Profile) (p : Point) (n : ℕ) (B : ℝ) : Prop where
  sm : Smooth f p
  bd : Small f p n 0 B

variable {a : Index → Index → Profile} {b : Index → Profile} {c : Profile}

theorem lin_eval (ha : ∀ i j, Smooth (a i j) p) (hb : ∀ i, Smooth (b i) p)
    (hc : Smooth c p) (hW : Smooth W p)
    (hp : p ∈ side) (he : ∀ᶠ y in 𝓝[side] p, lin a b c W y = 0) (w : Word) :
    (∑ i, ∑ j, partials (a i j * part i (part j W)) w p) +
      (∑ i, partials (b i * part i W) w p) + partials (c * W) w p = 0 := by
  have ha' i j := (ha i j).mul ((hW.part j).part i)
  have ha'' i := Smooth.sum (ha' i)
  have hb' i := (hb i).mul (hW.part i)
  have hf := (Smooth.sum ha'').add (Smooth.sum hb')
  have hg := hc.mul hW
  have hh : Smooth (lin a b c W) p := hf.add hg
  have h := word_zero hh hp he w
  unfold lin at h
  rw [(word_add hf hg w).eq_of_nhds,Pi.add_apply,
    (word_add (Smooth.sum ha'') (Smooth.sum hb') w).eq_of_nhds,Pi.add_apply,
    (dir_sum ha'' w).eq_of_nhds,(dir_sum hb' w).eq_of_nhds] at h
  simp only [(dir_sum (ha' _) w).eq_of_nhds] at h
  exact h

theorem sum_error {α : Type} [Fintype α] {x y : α → ℝ} {R : ℝ}
    (h : ∀ i, |x i - y i| ≤ R) :
    |(∑ i, x i) - ∑ i, y i| ≤ Fintype.card α * R := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem Good.restrict (h : Good f p n B) {m : ℕ} (hm : m ≤ n) :
    Small f p m 0 B := fun w hw => h.bd w (hw.trans hm)

theorem turn₂ (hw : Smooth W p) (i j : Index) (v : Word) :
    partials (part i (part j W)) v p = partials W (i :: j :: v) p := by
  rw [(turn (hw.part j) i v).eq_of_nhds,(turn hw j (i :: v)).eq_of_nhds]
  exact commute ((hw.word v).self_of_nhds) _ _

theorem second_error (ha : Good f p n B) (hW : Smooth W p)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hw : w.length ≤ n) (h : Small W p n 0 M)
    (i j : Index) :
    |partials (f * part i (part j W)) w p -
      (f p * partials W (i :: j :: w) p +
        ∑ k : Fin w.length, part (w.get k) f p * partials W (i :: j :: w.eraseIdx k.val) p)|
    ≤ err w B M := by
  have hl : Small (part i (part j W)) p w.length 2 M := by
    intro v hv
    rw [turn₂ hW]
    exact h _ (by simp; omega)
  have h₀ := twice ha.sm ((hW.part j).part i) hB hM (ha.restrict hw) hl
  rw [sub_add_eq_sub_sub]
  simpa only [first,turn₂ hW] using h₀

theorem first_error (ha : Good f p n B) (hW : Smooth W p)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hw : w.length ≤ n) (h : Small W p n 0 M)
    (i : Index) :
    |partials (f * part i W) w p - f p * partials W (i :: w) p| ≤ err w B M := by
  have hl : Small (part i W) p w.length 1 M := by
    intro v hv
    rw [(turn hW i v).eq_of_nhds]
    exact h _ (by simp; omega)
  rw [← (turn hW i w).eq_of_nhds]
  exact once ha.sm (hW.part i) hB hM (ha.restrict hw) hl

theorem row_eq (L : Law) (l t : ℝ) (V W : Profile) (p : Point) (w : Word) :
    row L l t V W p w =
      (∑ i, ∑ j, (principal L l t V i j p * partials W (i :: j :: w) p +
        ∑ k : Fin w.length, part (w.get k) (principal L l t V i j) p *
          partials W (i :: j :: w.eraseIdx k.val) p)) +
        ∑ i, drift L l t V p i * partials W (i :: w) p := by
  simp only [Finset.sum_add_distrib]
  delta row
  rw [add_right_comm]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem combine {a b c d e R : ℝ} (h : a + b + c = 0) (ha : |a - d| ≤ 6*(6*R))
    (hb : |b - e| ≤ 6*R) (hc : |c| ≤ R) : |d+e| ≤ 43 * R := by
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

def driftFn (L : Law) (l t : ℝ) (V : Profile) (i : Index) (p : Point) := drift L l t V p i

theorem remainder (ha : ∀ i j, Good (principal L l t V i j) p n B)
    (hb : ∀ i, Good (driftFn L l t V i) p n B) (hc : Good c p n B)
    (hB : 0 ≤ B) (hW : Smooth W p) (hp : p ∈ side)
    (he : ∀ᶠ y in 𝓝[side] p, lin (principal L l t V) (driftFn L l t V) c W y = 0) :
    Remainder L l t V W p n (43 * (2:ℝ)^n * B) := by
  intro M hM hm w hw
  have h : Small W p n 0 M := fun w h => hm w h
  have hM' := zero_le_one.trans hM
  have hx := lin_eval (fun i j => (ha i j).sm) (fun i => (hb i).sm) hc.sm hW hp he w
  have ha' := sum_error fun i => sum_error fun j => second_error (ha i j) hW hB hM' hw h i j
  have hb' := sum_error fun i => first_error (hb i) hW hB hM' hw h i
  have hc' := product hc.sm hW (hc.restrict hw) (show Small W p w.length 0 M
    from fun v hv => h v (hv.trans hw))
  simp only [show (Fintype.card Index : ℝ) = 6 by norm_num [Index]] at ha' hb'
  rw [row_eq]
  apply (combine hx ha' hb' hc').trans
  unfold err
  rw [mul_assoc (43:ℝ) _ B,mul_assoc (43:ℝ),mul_assoc ((2:ℝ)^n)]
  gcongr; norm_num

end Submission.Obl.Clifford__rimDirectionRows.Direction
