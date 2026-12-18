import Submission.Obl.Clifford__prescribedCollar.Patch
import Submission.Obl.Clifford__rimSolutionRows.Family

/-!
# Differentiating coefficients along the prescribed path

The argument of a coefficient has l in its scale coordinate, independently
of the multiplier e on the profile. Translation in that coordinate commutes
with differentiation and lets us apply the word chain rule of o035.

Separate off the derivatives in the point argument alone, evaluated
at the actual jet. Every remaining term carries a factor e. The difference
from the zero jet will only be needed for the unshifted lower term.
-/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open Submission.Lib.CliffordSamples (Word partials basis)
open Submission.Obl.Clifford__rimDirectionRows.Direction
open Submission.Obl.Clifford__rimSolutionRows
open Submission.Obl.Clifford__collarJetBounds

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedCollar

open CliffordJacobi (dir dir_smooth)

structure Context where
  R : Region
  G : Args → ℝ
  nice : Nice R G

/-- Parameters of one row test. M need only control the word derivatives
of this particular V through the final order. -/
structure Frame (c : Context) where
  p : Point
  b : ℝ
  e : ℝ
  l : ℝ
  u : ℝ
  V : Profile
  M : ℝ
  side_mem : p ∈ side
  pos : 0 < e
  small : e ≤ 1
  scale : l ∈ Icc 0 (e^2)
  dec : u ∈ Icc 0 e
  sm : Smooth V p
  low : Size (c.R.n-1) V p c.R.K
  big : 1 ≤ M
  top : ∀ w : Word, w.length ≤ c.R.n → |partials V w p| ≤ M
  curr : (jet l b (e • V) p).1 ∈ c.R.S
  prev : (p,0,b,0) ∈ c.R.S
  eqn : ∀ᶠ y in 𝓝[side] p, CliffordPrescribedPath.eval c.R.L c.G l u b (e • V) y = 0
  base : ∀ᶠ y in 𝓝[side] p, c.R.L.lower (y,0,b,0) = 0

variable {c : Context} {F : Args → ℝ}

def explicitD (F : Args → ℝ) : Word → Args → ℝ
  | [] => F
  | a :: w => explicitD (dir (pointDir a) F) w

theorem explicit_nice {R : Region} (h : Nice R F) (w : Word) : Nice R (explicitD F w) := by
  induction w generalizing F with
  | nil => exact h
  | cons a w ih => exact ih (h.d _)

namespace Frame
variable (s : Frame c)

def input (s : Frame c) (y : Point) : Args := (jet s.l s.b (s.e • s.V) y).1

def along (s : Frame c) (F : Args → ℝ) : Profile := F ∘ s.input

def changeOfJet (s : Frame c) (F : Args → ℝ) (w : Word) :=
  (partials (s.along F) w s.p - explicitD F w (s.input s.p)) / s.e

def topSlope (s : Frame c) (F : Args → ℝ) (w : Word) :=
  ∑ i, dir (gradDir i) F (s.input s.p) * partials s.V (i :: w) s.p

theorem smooth_along (h : Nice c.R F) : Smooth (s.along F) s.p := by
  have hj (y : Point) (hy : ContDiffAt ℝ ∞ s.V y) : ContDiffAt ℝ ∞ s.input y :=
    (jet_sm (l := s.l) (t := s.b) (hy.const_smul s.e)).fst
  filter_upwards [s.sm, (hj _ s.sm.self_of_nhds).continuousAt.eventually (h _ s.curr)]
    with y hy hf using hf.comp y (hj y hy)

theorem translated_chain (h : Nice c.R F) (a : Index) (w : Word) :
    partials (s.along F) (a :: w) s.p =
      partials (s.along (dir (pointDir a) F)) w s.p +
        s.e * (partials (s.along (dir valDir F) * part a s.V) w s.p +
          ∑ i, partials (s.along (dir (gradDir i) F) * part i (part a s.V)) w s.p) := by
  let Δ : Args := (0,s.l-s.e^2,0,0)
  let T (z : Args) := z + Δ
  have ht (y : Point) : T (args s.e s.b s.V y) = s.input y := by
    simp [T,Δ,args,input,jet,Prod.mk_add_mk]
  have hh : ∀ᶠ z in 𝓝 (args s.e s.b s.V s.p), ContDiffAt ℝ ∞ (F ∘ T) z := by
    have he : ContDiff ℝ ∞ T := contDiff_id.add contDiff_const
    have hu : ∀ᶠ z in 𝓝 (T (args s.e s.b s.V s.p)), ContDiffAt ℝ ∞ F z :=
      ht _ ▸ h _ s.curr
    exact ((he.continuous.tendsto _).eventually hu).mono fun z hz => hz.comp z he.contDiffAt
  have hd (d : Args) : dir d (F ∘ T) ∘ args s.e s.b s.V = s.along (dir d F) := by
    funext y
    change fderiv ℝ (fun z => F (z + Δ)) (args s.e s.b s.V y) d = _
    rw [fderiv_comp_add_right]
    exact congrArg (dir d F) (ht y)
  have hf : (F ∘ T) ∘ args s.e s.b s.V = s.along F := funext fun y => congrArg F (ht y)
  simpa only [hf,hd] using chain_word s.sm hh a w

theorem split_deriv (F : Args → ℝ) (w : Word) :
    partials (s.along F) w s.p =
      explicitD F w (s.input s.p) + s.e * s.changeOfJet F w := by
  rw [changeOfJet,mul_div_cancel₀ _ s.pos.ne',add_sub_cancel]

theorem change_cons (h : Nice c.R F) (a : Index) (w : Word) :
    s.changeOfJet F (a :: w) = s.changeOfJet (dir (pointDir a) F) w +
      (partials (s.along (dir valDir F) * part a s.V) w s.p +
        ∑ i, partials (s.along (dir (gradDir i) F) * part i (part a s.V)) w s.p) := by
  rw [changeOfJet,s.translated_chain h,explicitD,s.split_deriv (dir (pointDir a) F)]
  rw [add_assoc, ← mul_add, add_sub_cancel_left,mul_div_cancel_left₀ _ s.pos.ne']

end Frame

namespace Words

theorem amplitude (c : Context) : Bd 1 (fun s : Frame c => s.e) :=
  Bd.of_le (c := 1) fun s => (abs_of_pos s.pos).trans_le s.small

theorem ratio (c : Context) : Bd 1 (fun s : Frame c => s.u / s.e) := by
  apply Bd.of_le (c := 1)
  intro s
  rw [abs_of_nonneg (div_nonneg s.dec.1 s.pos.le)]
  exact (div_le_one s.pos).2 s.dec.2

theorem full (w : Word) (hw : w.length ≤ c.R.n) :
    Bd Frame.M (fun s : Frame c => partials s.V w s.p) :=
  ⟨1,zero_le_one,fun s => (s.top w hw).trans_eq (one_mul _).symm⟩

theorem lower (w : Word) (hw : w.length < c.R.n) :
    Bd 1 (fun s : Frame c => partials s.V w s.p) := by
  apply Bd.of_le (c := Real.sqrt c.R.K)
  intro s
  have h := norm_word s.sm.self_of_nhds w 0
  rw [zero_add,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  exact h.trans (Real.le_sqrt_of_sq_le (s.low.2 _ (by omega)))

theorem eval_bd (h : Nice c.R F) :
    Bd 1 (fun s : Frame c => F (s.input s.p)) := by
  obtain ⟨A,hA⟩ := c.R.compact.exists_bound_of_continuousOn
    (f := F) (fun a ha => (h a ha).self_of_nhds.continuousAt.continuousWithinAt)
  exact Bd.of_le (c := A) fun s => (Real.norm_eq_abs _).symm.trans_le (hA _ s.curr)

/-- Through n-2 the first jet used in the composition needs at most
the derivatives for which a uniform bound was already given. -/
theorem low_coeff (h : Nice c.R F) (w : Word) (hw : w.length + 2 ≤ c.R.n) :
    Bd 1 (fun s : Frame c => partials (s.along F) w s.p) := by
  obtain ⟨A,hA,ha⟩ := compact_coeff (G := fun _ : Unit => F) c.R.compact
    (fun _ x hx => (h x hx).self_of_nhds) w.length
  let D := 1 + Real.sqrt c.R.K
  have hd : 1 ≤ D := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  apply Bd.of_le (c := w.length.factorial * A * D ^ w.length)
  intro s
  have hs : ∀ᶠ y in 𝓝 s.p, ContDiffAt ℝ ∞ s.input y := s.sm.mono fun y hy =>
    (jet_sm (l := s.l) (t := s.b) (hy.const_smul s.e)).fst
  suffices hg : Good (F ∘ s.input) s.p w.length (w.length.factorial * A * D ^ w.length)
    from hg.bd w le_rfl
  refine composite_bound hs (h _ s.curr) hA hd (ha () _ s.curr) ?_
  intro k hk hkw
  have hv := s.sm.self_of_nhds
  have hu := hv.const_smul s.e
  have hk' (j : ℕ) (hj : j ≤ c.R.n - 1) : ‖iteratedFDeriv ℝ j (s.e • s.V) s.p‖ ≤ D := by
    rw [iteratedFDeriv_const_smul_apply (hv.of_le (by simp)),norm_smul,Real.norm_eq_abs,
      abs_of_pos s.pos]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.small).trans
      ((Real.le_sqrt_of_sq_le (s.low.2 _ hj)).trans (le_add_of_nonneg_left zero_le_one))
  have hb : Bound (fun y => ((s.e • s.V) y, fderiv ℝ (s.e • s.V) y)) s.p k D :=
    (show Bound (s.e • s.V) s.p k D from ⟨hu,hk' _ (by omega)⟩).pair
      ⟨deriv_smooth hu, by rw [norm_iteratedFDeriv_fderiv]; exact hk' _ (by omega)⟩
  exact ((id_bound hk hd).pair ((const_bound hk hd s.l).pair
    ((const_bound hk hd s.b).pair hb))).le.trans (le_self_pow₀ hd (by omega))

theorem change_lower (h : Nice c.R F) (w : Word) (hw : w.length < c.R.n) :
    Bd Frame.M (fun s : Frame c => s.changeOfJet F w) := by
  induction w generalizing F with
  | nil =>
    apply (Bd.zero Frame.M).congr
    intro s
    change 0 = (F (s.input s.p) - F (s.input s.p)) / s.e
    simp
  | cons a w ih =>
    rw [List.length_cons] at hw
    have prod (d : Args) (t : Word) (ht : t.length ≤ 2) :
        Bd Frame.M (fun s : Frame c => partials (s.along (dir d F) * partials s.V t) w s.p) := by
      apply prod_bd (fun s => s.smooth_along (h.d d)) (fun s => s.sm.word t)
      intro r v hrv
      have he (V : Profile) : partials V (v ++ t) = partials (partials V t) v := by
        clear hrv
        induction v with
        | nil => rfl
        | cons i v ih =>
          rw [List.cons_append,partials,ih]
          rfl
      apply ((low_coeff (h.d d) r (by omega)).mul
        (full (v ++ t) (by rw [List.length_append]; omega))).congr
      exact fun s => by rw [he]
    have hv := prod valDir [a] (by simp)
    have hg := Bd.sum fun i => prod (gradDir i) [i,a] (by simp)
    exact ((ih (h.d (pointDir a)) (by omega)).add (hv.add hg)).congr fun s =>
      (s.change_cons h a w).symm

theorem mixed_product (h : Nice c.R F) (r v : Word) (hr : r.length < c.R.n)
    (hv : v.length ≤ c.R.n) (hs : r.length + v.length ≤ c.R.n + 2) :
    Bd Frame.M (fun s : Frame c => partials (s.along F) r s.p * partials s.V v s.p) := by
  by_cases hv' : v.length < c.R.n
  · have ht := ((eval_bd (c := c) (explicit_nice h r)).weaken Frame.big).add
      ((amplitude c).mul (change_lower h r hr))
    exact (ht.mul_right (lower v hv')).congr fun s => by rw [s.split_deriv]
  have := c.R.hn
  exact (low_coeff h r (by omega)).mul (full v hv)

/-- Only a derivative on the slope followed by all the remaining
derivatives on the same factor can require order n+1. -/
theorem change_top (h : Nice c.R F) (w : Word) (hw : w.length ≤ c.R.n) :
    Bd Frame.M (fun s : Frame c => s.changeOfJet F w - s.topSlope F w) := by
  cases w with
  | nil =>
    have h₀ := change_lower h [] (by have := c.R.hn; simp; omega)
    exact h₀.sub (Bd.sum fun i => (eval_bd (h.d (gradDir i))).mul
      (full [i] (by have := c.R.hn; simp; omega)))
  | cons a w =>
    rw [List.length_cons] at hw
    have hd := change_lower (h.d (pointDir a)) w (by omega)
    have hv : Bd Frame.M (fun s : Frame c =>
        partials (s.along (dir valDir F) * part a s.V) w s.p) := by
      apply prod_bd (fun s => s.smooth_along (h.d valDir)) (fun s => s.sm.part a)
      intro r v hrv
      apply (mixed_product (h.d valDir) r (a :: v) (by omega)
        (by simp; omega) (by simp; omega)).congr
      exact fun s => by rw [(turn s.sm a v).eq_of_nhds]
    have hg (i : Index) : Bd Frame.M (fun s : Frame c =>
        partials (s.along (dir (gradDir i) F) * part i (part a s.V)) w s.p -
        s.along (dir (gradDir i) F) s.p * partials (part i (part a s.V)) w s.p) := by
      apply once_bd (fun s => s.smooth_along (h.d (gradDir i))) (fun s => (s.sm.part a).part i)
      intro r v hrv hr
      apply (mixed_product (h.d (gradDir i)) r (i :: a :: v)
        (by omega) (by simp; omega) (by simp; omega)).congr
      exact fun s => by rw [turn₂ s.sm]
    apply (hd.add (hv.add (Bd.sum hg))).congr
    intro s
    simp only [s.change_cons h,turn₂ s.sm,Finset.sum_sub_distrib,← add_sub_assoc]
    rfl

theorem coeff_error (h : Nice c.R F) (w : Word) (hw : w.length ≤ c.R.n) :
    Bd Frame.M (fun s : Frame c => partials (s.along F) w s.p - s.e * s.topSlope F w) := by
  have he := (eval_bd (c := c) (explicit_nice h w)).weaken Frame.big
  apply (he.add ((amplitude c).mul (change_top h w hw))).congr
  intro s
  rw [s.split_deriv,mul_sub,add_sub_assoc]

theorem explicit_zero (s : Frame c) (w : Word) :
    explicitD c.R.L.lower w (s.p,0,s.b,0) = 0 := by
  have h0 (y : Point) : args 0 s.b s.V y = (y,0,s.b,0) := by simp [args,jet]
  have hb : args 0 s.b s.V s.p ∈ c.R.S := by rw [h0]; exact s.prev
  have he (f : Args → ℝ) (hf : Nice c.R f) :
      explicitD f w (s.p,0,s.b,0) = partials (f ∘ args 0 s.b s.V) w s.p := by
    induction w generalizing f with
    | nil => simp [explicitD,partials,h0]
    | cons a w ih =>
      rw [explicitD,ih _ (hf.d _),chain_word s.sm (hf _ hb),zero_mul,add_zero]
  rw [he _ (nice_lower c.R)]
  apply word_zero (pull_smooth s.sm (nice_lower c.R _ hb)) s.side_mem
  simpa only [Function.comp_apply,h0] using s.base

theorem jet_distance (s : Frame c) :
    ‖s.input s.p - (s.p,0,s.b,0)‖ ≤ s.e * Real.sqrt c.R.K := by
  have hk : 1 ≤ Real.sqrt c.R.K := Real.one_le_sqrt.mpr s.low.1
  have hl : s.l ≤ s.e * Real.sqrt c.R.K := by
    apply s.scale.2.trans
    rw [sq]
    exact mul_le_mul_of_nonneg_left (s.small.trans hk) s.pos.le
  have hm := size_state (e := s.e) s.sm.self_of_nhds (show Size 3 s.V s.p c.R.K from
    ⟨s.low.1,fun j hj => s.low.2 j (by have := c.R.hn; omega)⟩)
  rw [abs_of_pos s.pos,Prod.norm_def,max_le_iff] at hm
  simp only [Frame.input,jet,Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,max_le_iff,
    norm_zero,Real.norm_eq_abs,abs_of_nonneg s.scale.1]
  exact ⟨s.scale.1.trans hl,hl,s.scale.1.trans hl,
    by simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] using hm.1⟩

theorem forcing_bd (c : Context) (w : Word) :
    Bd 1 (fun s : Frame c => explicitD c.R.L.lower w (s.input s.p) / s.e) := by
  let f := explicitD c.R.L.lower w
  have h : Nice c.R f := explicit_nice (nice_lower c.R) w
  have hh : LocallyLipschitzOn c.R.S f := by
    intro z hz
    obtain ⟨L,T,hT,hL⟩ := ((h z hz).self_of_nhds.of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨L,T,mem_nhdsWithin_of_mem_nhds hT,hL⟩
  obtain ⟨L,hL⟩ := hh.exists_lipschitzOnWith_of_compact c.R.compact
  apply Bd.of_le (c := L * Real.sqrt c.R.K)
  intro s
  have hd := (hL.norm_sub_le s.curr s.prev).trans
    (mul_le_mul_of_nonneg_left (jet_distance s) L.coe_nonneg)
  change ‖f (s.input s.p) - f (s.p,0,s.b,0)‖ ≤ _ at hd
  rw [show f (s.p,0,s.b,0) = 0 from explicit_zero s w,sub_zero,Real.norm_eq_abs,
    mul_left_comm,mul_comm s.e] at hd
  rw [abs_div,abs_of_pos s.pos,div_le_iff₀ s.pos]
  exact hd

theorem lower_error (w : Word) (hw : w.length ≤ c.R.n) :
    Bd Frame.M (fun s : Frame c =>
      (partials (s.along c.R.L.lower) w s.p + s.u * partials (s.along c.G) w s.p) / s.e -
      (s.topSlope c.R.L.lower w + s.u * s.topSlope c.G w)) := by
  have hL := (forcing_bd c w).weaken Frame.big
  have hG := (ratio c).mul (coeff_error c.nice w hw)
  apply ((hL.add (change_top (nice_lower c.R) w hw)).add hG).congr
  intro s
  rw [s.split_deriv c.R.L.lower]
  have := s.pos.ne'
  field_simp
  ring

end Words
end Submission.Obl.Clifford__prescribedCollar
