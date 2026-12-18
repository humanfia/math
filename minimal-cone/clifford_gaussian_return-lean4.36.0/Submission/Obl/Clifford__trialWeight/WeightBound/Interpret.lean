-- Reading the axes follows o046 x0120 2aeb69cd, WeightBound/Area.lean.
import Submission.Obl.Clifford__trialWeight.WeightBound.Direct
import Submission.Obl.Clifford__trialWeight.Polar
import Submission.Obl.Clifford__trialGrowth.Certificate

/-! # Interpreting the packed test for all functions satisfying Fits -/
open Submission.Lib.CliffordAngular.Angular (dr dt Function2)
open Submission.Lib.CliffordAngular.Spectral (cheb)
open Submission.Lib.CliffordJetTable (Fits base)
open Set
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Direct
open Submission.Obl.Clifford__trialGrowth
open Tensor Series Pack Compute
open scoped Grid

/-- Moving a computed value by at most k units only requires increasing
the error field. The polynomial and its coefficient bound stay fixed. -/
def perturb {r : Grid} {p : Point r} (b : Compute.Pair p) (k : ℕ) (z : ℝ)
    (h : |z - b.real| * r.unit ≤ (k : ℝ)) : Compute.Pair p := by
  refine ⟨inflate b.code k,z,?_⟩
  intro ok
  obtain ⟨P,hP,hv,he⟩ := b.sound ok
  refine ⟨P,hP,hv,?_⟩
  let f := r.factor (wave p.s) (wave p.t)
  have hf : ‖(z:ℂ)*f - (b.real:ℂ)*f‖ ≤ (k:ℝ) := by
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show ‖f‖ = (r.unit:ℝ) from r.factor_norm (norm_wave _) (norm_wave _)]
    exact h
  change _ ≤ ((b.code.cell.err + k:ℕ):ℝ)
  rw [Nat.cast_add,add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hf he)

theorem scale : (grid.unit : ℝ) = (2:ℝ)^44 := by
  norm_num [grid,Grid.unit,bit_eq]

theorem read_axes (s x : ℝ) :
    Compute.read grid unit 0 0 s x = 1 ∧ Compute.read grid rad 0 0 s x = s ∧
    Compute.read grid ang 0 0 s x = x := by
  delta Compute.read func scalar
  rw [scale]
  norm_num [repeatDiff,run,rest,cheb,unit,rad,ang,bit_eq]
  constructor <;> ring

theorem base_eq : base = sectionAt grid Repair.Short.rows 0 0 := by
  change Repair.rectangular 44 Submission.Lib.CliffordJetTable.B = _
  rw [← Repair.Short.equivalent]
  funext p
  rw [Repair.table,sectionAt,Compute.read,scale]

theorem target_eq (T : Rows) (s x : ℝ) :
    Compute.read grid T 0 0 s x = 2^36 * Repair.table 80 T (s,x) := by
  rw [Compute.read,scale,Repair.table]
  dsimp only
  ring

theorem formula_real (s x g d e : ℝ) : formula 1 s x g d e = 4 * Root.polar s x g d e := by
  simp only [formula,Root.polar,zsmul_eq_mul,Int.cast_ofNat]
  ring

theorem checked {p : Point grid} (o s x v a b t : Compute.Pair p) (g d e : ℝ)
    (hv : |g - v.real| ≤ 2/10^10) (ha : |d - a.real| ≤ 3/10^7)
    (hb : |e - b.real| ≤ 6/10^8)
    (hc : ((2^36:ℤ) • formula o.code s.code x.code (inflate v.code 3519)
      (inflate a.code 5277656) (inflate b.code 1055532) - (4:ℤ) • t.code).test 5000000 1) :
    |2^36 * formula o.real s.real x.real g d e - 4 * t.real| ≤ 5000000 := by
  let g' := perturb v 3519 g (by rw [scale]; norm_num; linarith only [hv])
  let d' := perturb a 5277656 d (by rw [scale]; norm_num; linarith only [ha])
  let e' := perturb b 1055532 e (by rw [scale]; norm_num; linarith only [hb])
  let u := (2^36:ℤ) • formula o s x g' d' e' - (4:ℤ) • t
  have hu : u.code.test 5000000 1 := hc
  have h := u.bound hu
  rw [Nat.cast_one,mul_one,Nat.cast_ofNat] at h
  change |(2^36:ℤ) • formula o.real s.real x.real g d e - (4:ℤ) • t.real| ≤ _ at h
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_ofNat] using h

set_option maxHeartbeats 1000000 in
theorem table_bound {L T : Rows} (hi : inputs L T) (hc : accurate L T)
    (he : base = sectionAt grid L 0 0)
    {F : Function2} (hf : Fits F) {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |Root.polar s x (F (s,x)) (dr F (s,x)) (dt F (s,x)) - Repair.table 80 T (s,x)| ≤
      19/10^6 := by
  simp only [inputs,Bool.and_eq_true,and_assoc] at hi
  obtain ⟨fo,ho,fr,hr,fx,hx',fl,hl,h10,h01,ft,ht⟩ := hi
  let p : Point grid := ⟨s,x,hs,hx,by decide +kernel⟩
  have h := checked (give p fo 0 0 ho) (give p fr 0 0 hr) (give p fx 0 0 hx')
    (give p fl 0 0 hl) (give p fl 1 0 h10) (give p fl 0 1 h01) (give p ft 0 0 ht)
    (F (s,x)) (dr F (s,x)) (dt F (s,x))
  simp only [Candidate.rep_code,Candidate.rep_real] at h
  have hF := hf s hs x hx
  rw [he,section_dr,section_dt _ _ 0 0 (section_smooth _ _ _)] at hF
  specialize h hF.1 hF.2.1 hF.2.2 hc
  dsimp only [p] at h
  obtain ⟨h₁,h₂,h₃⟩ := read_axes s x
  rw [h₁,h₂,h₃,formula_real,target_eq T, mul_left_comm (4:ℝ) (2^36),
    ← mul_sub,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2^36),abs_of_pos (by norm_num : (0:ℝ)<4)] at h
  linarith only [h]

end Submission.Obl.Clifford__trialWeight.Direct
