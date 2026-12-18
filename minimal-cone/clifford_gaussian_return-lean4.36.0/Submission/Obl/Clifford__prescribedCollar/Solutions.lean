import Submission.Obl.Clifford__prescribedCollar.Coefficients

/-!
# The rows of the normalized solution equation

Use the product estimates of o035 for the principal coefficients. The
terms retained from differentiating these coefficients and both lower
terms sum to the drift of the shifted law.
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

open Words
open CliffordJacobi (dir)

variable {c : Context} {F : Args → ℝ}

namespace Frame

def kept (s : Frame c) (F : Args → ℝ) (i j : Index) (w : Word) :=
  s.along F s.p * partials (partials s.V [i,j]) w s.p +
  first (s.along F) (partials s.V [i,j]) w s.p +
  (s.e * partials s.V [i,j] s.p) * s.topSlope F w

/-- For shorter words no term with two or more differentiations
of the coefficient can have a derivative above order n. At the top
order use the refined estimate for the coefficient itself. -/
theorem product_error (h : Nice c.R F) (i j : Index) (w : Word) (hw : w.length ≤ c.R.n) :
    Bd Frame.M (fun s : Frame c =>
      partials (s.along F * partials s.V [i,j]) w s.p - s.kept F i j w) := by
  let A := fun s : Frame c => s.along F
  let H := fun s : Frame c => partials s.V [i,j]
  have hs (s : Frame c) : Smooth (A s) s.p := s.smooth_along h
  have ht (s : Frame c) : Smooth (H s) s.p := s.sm.word _
  have hb := lower (c := c) [i,j] (by have := c.R.hn; simp; omega)
  have mid (r v : Word) (htot : r.length + v.length = w.length)
      (h₂ : 2 ≤ r.length) (hr : r.length < c.R.n) :
      Bd Frame.M (fun s : Frame c => partials (A s) r s.p * partials (H s) v s.p) := by
    apply (mixed_product h r (i :: j :: v) hr (by simp; omega) (by simp; omega)).congr
    intro s
    rw [← turn₂ s.sm]
    rfl
  rcases hw.eq_or_lt with hw' | hw'
  · have h₂ : 2 ≤ w.length := by have := c.R.hn; omega
    have hmid := middle_bd hs ht w h₂ fun r v hrv hr hv => mid r v hrv hr (by omega)
    apply (hmid.add ((coeff_error h w hw).mul_right hb)).congr
    intro s
    unfold A H kept
    ring
  · have hmid := twice_bd hs ht w fun r v hrv hr => mid r v hrv hr (by omega)
    have htop : Bd Frame.M (fun s : Frame c => s.topSlope F w) :=
      Bd.sum fun k => (eval_bd (h.d (gradDir k))).mul (full (k :: w) (by simp; omega))
    apply (hmid.sub (((amplitude c).mul hb).mul htop)).congr
    intro s
    unfold A H kept
    ring

variable (s : Frame c)

theorem differentiated (w : Word) :
    (∑ i, ∑ j, partials (s.along (field c.R.L i j) * partials s.V [i,j]) w s.p) +
    (partials (s.along c.R.L.lower) w s.p + s.u * partials (s.along c.G) w s.p) / s.e = 0 := by
  let A (i j : Index) := s.along (field c.R.L i j) * partials s.V [i,j]
  let T (y : Point) := ∑ i, ∑ j, A i j y
  have ha (i j : Index) : Smooth (A i j) s.p :=
    (s.smooth_along (nice_field c.R i j)).mul (s.sm.word _)
  have ht : Smooth T s.p := Smooth.sum fun i => Smooth.sum (ha i)
  have hl := s.smooth_along (nice_lower c.R)
  have hg := s.smooth_along c.nice
  have heq : ∀ᶠ y in 𝓝[side] s.p,
      (s.e • T + (s.along c.R.L.lower + s.u • s.along c.G)) y = 0 := by
    filter_upwards [s.eqn, s.sm.eventually_nhds.filter_mono nhdsWithin_le_nhds] with y hy hV
    have he (i j : Index) : s.e * A i j y =
        c.R.L.entry (s.input y) i j * partials (s.e • s.V) [i,j] y := by
      rw [part_scale hV]
      exact mul_left_comm s.e (c.R.L.entry (s.input y) i j) _
    rw [← hy]
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,T,Finset.mul_sum,he,
      CliffordPrescribedPath.eval,Law.eval,add_assoc]
    rfl
  have H := word_zero ((smooth_scale ht s.e).add (hl.add (smooth_scale hg s.u))) s.side_mem heq w
  rw [(word_add (smooth_scale ht s.e) (hl.add (smooth_scale hg s.u)) w).eq_of_nhds,Pi.add_apply,
    part_scale ht,(word_add hl (smooth_scale hg s.u) w).eq_of_nhds,Pi.add_apply,part_scale hg] at H
  have hex : partials T w s.p = ∑ i, ∑ j, partials (A i j) w s.p := by
    unfold T
    rw [(dir_sum (fun i => Smooth.sum (ha i)) w).eq_of_nhds]
    exact Finset.sum_congr rfl fun i _ => (dir_sum (ha i) w).eq_of_nhds
  rw [hex] at H
  refine (mul_eq_zero.mp (show s.e * _ = 0 from ?_)).resolve_left s.pos.ne'
  rw [mul_add,mul_div_cancel₀ _ s.pos.ne']
  exact H

def L (s : Frame c) := shift c.R.L c.G s.u

theorem drift_split (k : Index) :
    drift s.L s.l s.b (s.e • s.V) s.p k =
      (∑ i, ∑ j, (s.e * partials s.V [i,j] s.p) *
        dir (gradDir k) (field c.R.L i j) (s.input s.p)) +
        (dir (gradDir k) c.R.L.lower (s.input s.p) +
        s.u * dir (gradDir k) c.G (s.input s.p)) := by
  have hj : Joint c.R.L c.G (s.input s.p) :=
    ⟨(c.R.regular _ s.curr).self_of_nhds,(c.nice _ s.curr).self_of_nhds⟩
  have hv := (smooth_scale s.sm s.e).self_of_nhds
  unfold input at hj
  rw [L,drift_eq (hj.reg s.u) hv,resp_apply,hj.diff]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_) rfl
  have hm : (jet s.l s.b (s.e • s.V) s.p).2 (basis i) (basis j) =
      s.e * partials s.V [i,j] s.p :=
    (CliffordJacobi.dir_dir hv _ _).symm.trans (part_scale s.sm s.e [i,j])
  rw [hm]
  rfl

theorem retained (w : Word) :
    row s.L s.l s.b (s.e • s.V) s.V s.p w =
      (∑ i, ∑ j, s.kept (field c.R.L i j) i j w) +
        (s.topSlope c.R.L.lower w + s.u * s.topSlope c.G w) := by
  have he (i j : Index) (v : Word) :
      partials (partials s.V [i,j]) v s.p = partials s.V (i :: j :: v) s.p := turn₂ s.sm i j v
  rw [row_eq]
  simp only [kept, first, he, s.drift_split, topSlope,add_mul, Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Frame

theorem rows_bd (w : Word) (hw : w.length ≤ c.R.n) :
    Bd Frame.M (fun s : Frame c => row s.L s.l s.b (s.e • s.V) s.V s.p w) := by
  have hp := Bd.sum fun i => Bd.sum fun j =>
    Frame.product_error (c := c) (nice_field c.R i j) i j w hw
  have he := hp.add (lower_error w hw)
  apply ((Bd.zero Frame.M).sub he).congr
  intro s
  rw [s.retained, ← s.differentiated w]
  simp only [Finset.sum_sub_distrib]
  ring

theorem solutionRows {P : Law} {G : Args → ℝ} (Z : Zone P G)
    (n : ℕ) (hn : 4 ≤ n) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Point) (e l u b : ℝ) (V : Profile),
      p ∈ side → 0 < e → l ∈ Icc 0 (e^2) → u ∈ Icc 0 e →
      Smooth V p → Size (n-1) V p K → e ≤ 1 →
      jet l b (e • V) p ∈ Z.S → ((p,0,b,0),0) ∈ Z.S →
      (∀ᶠ y in 𝓝[side] p, CliffordPrescribedPath.eval P G l u b (e • V) y = 0) →
      (∀ᶠ y in 𝓝[side] p, P.lower (y,0,b,0) = 0) →
      Remainder (shift P G u) l b (e • V) V p n C := by
  let R : Region := {
    L := P
    S := Prod.fst '' Z.S
    compact := Z.compact.image continuous_fst
    regular := by
      rintro _ ⟨x,hx,rfl⟩
      exact (Z.joint x hx).mono fun _ h => h.1
    n := n
    hn := hn
    K := K }
  have hg : Nice R G := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Z.joint x hx).mono fun _ h => h.2
  let c : Context := ⟨R,G,hg⟩
  obtain ⟨C,hC,hr⟩ := Bd.uniform (List.finite_length_le Index n)
    (fun s : Frame c => s.big) (fun w hw => rows_bd (c := c) w hw)
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro p e l u b V hp he hl hu hV hK h₁ hc hz heq h₀ M hM hm w hw
  let s : Frame c := {
    p := p, e := e, l := l, u := u, b := b, V := V, M := M
    side_mem := hp, pos := he, small := h₁, scale := hl, dec := hu
    sm := hV, low := hK, big := hM, top := hm
    curr := ⟨_,hc,rfl⟩, prev := ⟨_,hz,rfl⟩
    eqn := heq, base := h₀ }
  exact hr w hw s

end Submission.Obl.Clifford__prescribedCollar
