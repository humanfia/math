import Submission.Obl.Clifford__rimSolutionRows.Chain

open Filter Set
open scoped Topology ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordSamples (Word partials basis)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open CliffordGaussianReturn
open Submission.Obl.Clifford__rimDirectionRows.Direction
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__rimSolutionRows

/-! The quantifiers used in the estimates. In a fixed region the degree
and the bound through the preceding order are fixed, but the solution,
scale, evaluation point and final jet bound may all vary. -/

structure Region where
  L : Law
  S : Set Args
  compact : IsCompact S
  regular : ∀ z ∈ S, ∀ᶠ y in 𝓝 z, RegularAt L y
  n : ℕ
  hn : 4 ≤ n
  K : ℝ

structure Trial (R : Region) where
  p : Point
  e : ℝ
  t : ℝ
  V : Profile
  B : ℝ
  hp : p ∈ side
  pos : 0 < e
  small : |e| ≤ 1
  smooth : Smooth V p
  size : Size (R.n - 1) V p R.K
  one : 1 ≤ B
  bound : ∀ w : Word, w.length ≤ R.n → |partials V w p| ≤ B
  mem : args e t V p ∈ R.S
  base : args 0 t V p ∈ R.S
  sol : ∀ᶠ y in 𝓝[side] p, R.L.eval (e^2) t (e • V) y = 0
  zero : ∀ᶠ y in 𝓝[side] p, R.L.lower (args 0 t V y) = 0

variable {R : Region} {F : Args → ℝ}

def Nice (R : Region) (F : Args → ℝ) : Prop :=
  ∀ z ∈ R.S, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F y

theorem nice_field (R : Region) (i j : Index) : Nice R (field R.L i j) :=
  fun z hz => (R.regular z hz).mono fun _ h => h.1 i j

theorem nice_lower (R : Region) : Nice R R.L.lower :=
  fun z hz => (R.regular z hz).mono fun _ h => h.2

theorem Nice.d (h : Nice R F) (d : Args) : Nice R (dir d F) :=
  fun z hz => (h z hz).mono fun _ hy => dir_smooth hy d

namespace Trial

variable (s : Trial R)

def pull (s : Trial R) (F : Args → ℝ) := F ∘ args s.e s.t s.V

def refFn (s : Trial R) (F : Args → ℝ) := F ∘ args 0 s.t s.V

def increment (s : Trial R) (F : Args → ℝ) (w : Word) :=
  (partials (s.pull F) w s.p - partials (s.refFn F) w s.p) / s.e

def slope (s : Trial R) (F : Args → ℝ) (w : Word) :=
  ∑ i, s.pull (dir (gradDir i) F) s.p * partials s.V (i :: w) s.p

theorem pull_sm (h : Nice R F) : Smooth (s.pull F) s.p :=
  pull_smooth s.smooth (h _ s.mem)

theorem ref_sm (h : Nice R F) : Smooth (s.refFn F) s.p :=
  pull_smooth s.smooth (h _ s.base)

theorem ref_cons (h : Nice R F) (a : Index) (w : Word) :
    partials (s.refFn F) (a :: w) s.p = partials (s.refFn (dir (pointDir a) F)) w s.p := by
  simpa only [refFn,zero_mul,add_zero] using chain_word s.smooth (h _ s.base) a w

theorem pull_eq (F : Args → ℝ) (w : Word) :
    partials (s.pull F) w s.p =
    partials (s.refFn F) w s.p + s.e * s.increment F w := by
  rw [increment, mul_div_cancel₀ _ s.pos.ne']
  ring

theorem increment_cons (h : Nice R F) (a : Index) (w : Word) :
    s.increment F (a :: w) =
      s.increment (dir (pointDir a) F) w +
      (partials (s.pull (dir valDir F) * part a s.V) w s.p +
        ∑ i, partials (s.pull (dir (gradDir i) F) * part i (part a s.V)) w s.p) := by
  rw [increment, s.ref_cons h, pull, chain_word s.smooth (h _ s.mem)]
  unfold increment pull
  have he := s.pos.ne'
  field_simp
  ring

theorem arg_dist :
    ‖args s.e s.t s.V s.p - args 0 s.t s.V s.p‖ ≤ (1 + Real.sqrt R.K) * s.e := by
  have hs : Size 3 s.V s.p R.K :=
    ⟨s.size.1, fun j hj => s.size.2 _ (by have := R.hn; omega)⟩
  have hu := size_state (e := s.e) s.smooth.self_of_nhds hs
  rw [Prod.norm_def, max_le_iff, abs_of_pos s.pos] at hu
  let u := s.e • s.V
  have hc : ‖(u s.p,fderiv ℝ u s.p)‖ ≤ (1 + Real.sqrt R.K) * s.e := by
    apply hu.1.trans
    nlinarith [s.pos]
  have he : ‖s.e^2‖ ≤ (1 + Real.sqrt R.K) * s.e := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (s.small.trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))) s.pos.le
  rw [← dist_eq_norm]
  have hb : args 0 s.t s.V s.p = (s.p,0,s.t,(0 : Jet)) := by
    simp [args,jet, fderiv_zero]
  rw [hb]
  change dist (s.p,s.e^2,s.t,(u s.p,fderiv ℝ u s.p)) _ ≤ _
  have hn : 0 ≤ (1 + Real.sqrt R.K) * s.e := (norm_nonneg _).trans hc
  simp only [Prod.dist_eq, dist_self, max_le_iff, dist_zero_right]
  exact ⟨hn,he,hn,hc⟩

end Trial

theorem bd_e (R : Region) : Bd 1 (fun s : Trial R => s.e) :=
  Bd.of_le Trial.small

theorem bd_V_low (w : Word) (hw : w.length ≤ R.n - 1) :
    Bd 1 (fun s : Trial R => partials s.V w s.p) := by
  apply Bd.of_le (c := Real.sqrt R.K)
  intro s
  have h := norm_word s.smooth.self_of_nhds w 0
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,zero_add] at h
  exact h.trans (Real.le_sqrt_of_sq_le (s.size.2 _ hw))

theorem bd_V (w : Word) (hw : w.length ≤ R.n) :
    Bd Trial.B (fun s : Trial R => partials s.V w s.p) :=
  ⟨1,zero_le_one,fun s => by rw [one_mul]; exact s.bound w hw⟩

theorem Nice.ref_bd (h : Nice R F) (w : Word) :
    Bd 1 (fun s : Trial R => partials (s.refFn F) w s.p) := by
  induction w generalizing F with
  | nil =>
    obtain ⟨C,hC⟩ := R.compact.exists_bound_of_continuousOn (f := F)
      (fun z hz => (h z hz).self_of_nhds.continuousAt.continuousWithinAt)
    exact Bd.of_le (c := C) fun s => by
      rw [← Real.norm_eq_abs]
      exact hC _ s.base
  | cons a w ih =>
    exact (ih (h.d (pointDir a))).congr fun s => (s.ref_cons h a w).symm

theorem Nice.increment_nil (h : Nice R F) :
    Bd 1 (fun s : Trial R => s.increment F []) := by
  have hl : LocallyLipschitzOn R.S F := by
    intro z hz
    obtain ⟨K,u,hu,hu'⟩ := ((h z hz).self_of_nhds.of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨K,u,mem_nhdsWithin_of_mem_nhds hu,hu'⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact R.compact
  apply Bd.of_le (c := K * (1 + Real.sqrt R.K))
  intro s
  rw [Trial.increment,abs_div,abs_of_pos s.pos,div_le_iff₀ s.pos,← Real.norm_eq_abs,mul_assoc]
  exact (hK.norm_sub_le s.mem s.base).trans (mul_le_mul_of_nonneg_left s.arg_dist K.coe_nonneg)

end Submission.Obl.Clifford__rimSolutionRows
