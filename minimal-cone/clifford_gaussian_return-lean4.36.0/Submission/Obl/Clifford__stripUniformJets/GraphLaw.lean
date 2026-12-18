import Submission.Obl.Clifford__collarJetBounds.RimWeight
import Submission.Obl.Clifford__collarJetBounds.RimSymbol.Algebra
import Submission.Obl.Clifford__rimSolutionRows

/-! # The spatial graph equation

Use the height U with the sign convention xᵢ = −U. The defining function xᵢ + U
then has i-derivative one. Adding the vanishing term Uᵢᵢ gives coercivity in
the otherwise missing direction. We encode this equation as a collar law.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets

namespace Graph
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn
open RimSymbol (total pair divided)
open RimWeight (atJet)
variable {i : Fin 5} {p : Point} {U : Profile} {l : ℝ}

def slope (i : Fin 5) (z : Args) := coord i + z.2.2.2.2
def form (i : Fin 5) (z : Args) :=
  total z.2.1 z.1 (slope i z) (.id ℝ Point) (space i)

def law (i : Fin 5) : Law where
  spatial j k z := form i z (pair (some j) (some k))
  mixed j z := divided (slope i z) (.id ℝ Point) (some j)
  normal z := divided (slope i z) (.id ℝ Point) none
  lower z := rest z.2.1 z.1 (slope i z)

theorem entries (i : Fin 5) (z : Args) (a b : Index) :
    (law i).entry z a b = form i z (pair a b) := by
  have ht (k : Index) : form i z (pair none k) =
      factor z * divided (slope i z) (.id ℝ Point) k :=
    RimSymbol.height _ _ _ (fun _ => rfl) rfl _
  cases a <;> cases b
  · exact (ht none).symm
  · exact (ht _).symm
  · rw [form,RimSymbol.symm]; exact (ht _).symm
  · rfl

theorem regular (i : Fin 5) (z : Args) : RimWeight.Smooth (law i) z := by
  have hd : ContDiffAt ℝ ∞ (slope i) z := by unfold slope; fun_prop
  have hl : ContDiffAt ℝ ∞ (fun z : Args => z.2.1) z := by fun_prop
  have hf : ContDiffAt ℝ ∞ (form i) z :=
    (principal_sm hl contDiffAt_fst hd contDiffAt_const).add contDiffAt_const
  refine ⟨fun a b => ?_,?_,rest_sm hl contDiffAt_fst hd,fun a b => RimSymbol.symm ..⟩
  · change ContDiffAt ℝ ∞ (fun y => (law i).entry y a b) z
    simp only [entries]
    exact hf.clm_apply contDiffAt_const
  · change ContDiffAt ℝ ∞ (fun z => divided (slope i z) (.id ℝ Point) none) z
    simp only [RimSymbol.divided_eq _ (fun _ => rfl : ∀ v : Point,
      ((ContinuousLinearMap.id ℝ Point) v).2 = v.2)]
    exact ContDiffAt.sum fun k _ => (hd.clm_apply contDiffAt_const).pow _

theorem law_eq (h : ContDiffAt ℝ ∞ U p) (i : Fin 5) (l : ℝ) :
    (law i).eval l 0 U p = equation l ((coord i : Profile) + U) p +
      fderiv ℝ (fderiv ℝ U) p (space i) (space i) := by
  let z := atJet l 0 U p
  have hd : fderiv ℝ ((coord i : Profile) + U) =ᶠ[𝓝 p] fun x => coord i + fderiv ℝ U x := by
    filter_upwards [near_diff h] with x hx
    exact ((coord i).hasFDerivAt.add hx.hasFDerivAt).fderiv
  have he : CliffordElliptic.dd ((coord i : Profile) + U) p = CliffordElliptic.dd U p := by
    rw [CliffordElliptic.dd,hd.fderiv_eq]
    exact (((deriv_smooth h).differentiableAt (by simp)).hasFDerivAt.const_add _).fderiv
  have hh : (law i).eval l 0 U p = form i z (CliffordElliptic.dd U p) + (law i).lower z := by
    change (∑ a, ∑ b, (law i).entry z a b * partials U [a,b] p) + (law i).lower z = _
    congr 1
    rw [← RimSymbol.contract (form i z)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg₂ (· * ·) (entries ..) (dir_dir h _ _)
  rw [hh,equation_parts (H := (coord i : Profile) + U) ((coord i).contDiff.contDiffAt.add h),hd.eq_of_nhds,he,
    form,total,add_apply,principal_apply,RimSymbol.quad_eq,add_right_comm]
  rfl

/-- Put the scale in the second parameter slot for use with the row estimate
at unit amplitude. -/
def packed (L : Law) : Law where
  spatial a b z := L.spatial a b (z.1,z.2.2.1,0,z.2.2.2)
  mixed a z := z.2.2.1 * L.mixed a (z.1,z.2.2.1,0,z.2.2.2)
  normal z := z.2.2.1 * L.normal (z.1,z.2.2.1,0,z.2.2.2)
  lower z := L.lower (z.1,z.2.2.1,0,z.2.2.2)

theorem packed_entry (L : Law) (p : Point) (t : ℝ) (j : Jet) (a b : Index) :
    (packed L).entry (p,1,t,j) a b = L.entry (p,t,0,j) a b := by
  cases a <;> cases b <;> simp only [Law.entry,packed,factor] <;> ring

theorem packed_row (L : Law) (l : ℝ) (U : Profile) (p : Point) (w : Word) :
    row (packed L) 1 l U U p w = row L l 0 U U p w := by
  have he (a b : Index) : CliffordRimJets.principal (packed L) 1 l U a b =
      CliffordRimJets.principal L l 0 U a b := funext fun _ => packed_entry ..
  simp only [row,he,drift,packed_entry]
  rfl

open Submission.Obl.Clifford__rimDirectionRows.Direction (RegularAt)
open Submission.Obl.Clifford__rimSolutionRows

theorem packed_regular (i : Fin 5) (z : Args) : RegularAt (packed (law i)) z := by
  let f := fun z : Args => (z.1,z.2.2.1,(0:ℝ),z.2.2.2)
  have hf : ContDiffAt ℝ ∞ f z := by unfold f; fun_prop
  refine ⟨fun a b => ?_, (regular i (f z)).lower.comp z hf⟩
  have h := (regular i (f z)).entry a b
  have he : (fun y : Args => (packed (law i)).entry y a b) =
      fun y => (if a = none ∨ b = none then y.2.1 else 1) *
        RimWeight.field (law i) a b (f y) := by
    ext y
    cases a <;> cases b <;> simp [RimWeight.field,Law.entry,f,packed,factor] <;> ring
  change ContDiffAt ℝ ∞ (fun y : Args => (packed (law i)).entry y a b) z
  rw [he]
  exact ContDiffAt.mul (by split_ifs <;> fun_prop) (h.comp z hf)

open Submission.Obl.Clifford__rimDirectionRows.Direction (side jet)
open Metric

set_option maxHeartbeats 800000 in
theorem rows (i : Fin 5) {n : ℕ} (hn : 4 ≤ n) (K : ℝ) (S : Set Point)
    (hs : IsCompact S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ S, 0 ≤ p.2 → ∀ l ∈ Icc (0:ℝ) 1, ∀ U : Profile,
      (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ U y) → Size (n-1) U p K →
      (∀ᶠ y in 𝓝[side] p, (law i).eval l 0 U y = 0) →
        Remainder (law i) l 0 U U p n C := by
  let R : Region := {
    L := packed (law i)
    S := S ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ closedBall (0 : Jet) (Real.sqrt K)
    compact := hs.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall ..)))
    regular := fun _ _ => Eventually.of_forall (packed_regular i)
    n := n
    hn := hn
    K := K }
  obtain ⟨C,hC,hc⟩ := Bd.uniform (List.finite_length_le Index n)
    (fun s : Trial R => s.one) (fun w hw => row_bd (R := R) w hw)
  refine ⟨C,hC,?_⟩
  intro p hp hp' l hl U hu hk he B hB hb w hw
  have hv := RimWeight.size_state (e := 1) hu.self_of_nhds
    (show Size 3 U p K from ⟨hk.1, fun j hj => hk.2 _ (by omega)⟩)
  rw [one_smul,abs_one,one_mul,Prod.norm_def,max_le_iff] at hv
  have hm : args 1 l U p ∈ R.S := by
    simp only [args,jet,one_smul,one_pow]
    exact ⟨hp,⟨zero_le_one,le_rfl⟩,hl,by simpa [mem_closedBall] using hv.1⟩
  have h₀ : args 0 l U p ∈ R.S := by
    simp only [args,jet,zero_smul,zero_pow (by decide : 2 ≠ 0),Pi.zero_apply,fderiv_zero]
    exact ⟨hp,⟨le_rfl,zero_le_one⟩,hl,by
      change (0 : Jet) ∈ closedBall 0 _
      simp [mem_closedBall]⟩
  have hz : ∀ᶠ y in 𝓝[side] p, R.L.lower (args 0 l U y) = 0 := by
    filter_upwards with y
    simp [R,packed,law,args,jet,slope,rest,coord,timeDir]
  have hsol : ∀ᶠ y in 𝓝[side] p, R.L.eval ((1:ℝ)^2) l ((1:ℝ) • U) y = 0 := by
    filter_upwards [he] with y hy
    change (packed (law i)).eval ((1:ℝ)^2) l ((1:ℝ) • U) y = 0
    simp only [one_pow,one_smul,Law.eval,packed_entry]
    exact hy
  let s : Trial R := ⟨p,1,l,U,B,hp',one_pos,abs_one.le,hu,hk,hB,hb,hm,h₀,hsol,hz⟩
  have h := hc w hw s
  change |row (packed (law i)) ((1:ℝ)^2) l ((1:ℝ) • U) U p w| ≤ C * B at h
  rwa [one_pow,one_smul,packed_row] at h

end Graph
end Submission.Obl.Clifford__stripUniformJets
