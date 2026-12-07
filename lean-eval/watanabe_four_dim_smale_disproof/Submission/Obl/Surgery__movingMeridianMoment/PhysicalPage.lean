import Submission.Obl.Surgery__movingMeridianMoment.DeletionPath
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIFiveCoordinates

/-! Coordinates, endpoints, and hole protection for the saturated meridians. -/

namespace Submission.Obl.Surgery__movingMeridianMoment.PhysicalPage
open Set Filter Topology
open scoped ContDiff unitInterval
open TypeIISurface CoherentDeletions
open Submission.Lib.SurgeryVertex (Moving Leaf)

noncomputable section

abbrev D := ℝ × ℝ × V
abbrev W (M : Motion) := (filled M).vertex.region

def spatial : (Fin 5 → ℝ) ≃ₗ[ℝ] D where
  toFun x := (x 0, x 4, WithLp.toLp 2 ((⟨x 1,x 2⟩ : ℂ), x 3))
  invFun z := ![z.1,z.2.2.fst.re,z.2.2.fst.im,z.2.2.snd,z.2.1]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    refine Prod.ext rfl (Prod.ext rfl ((WithLp.ofLp_injective 2) (Prod.ext ?_ rfl)))
    change (⟨a * x 1, a * x 2⟩ : ℂ) = a • (⟨x 1,x 2⟩ : ℂ)
    apply Complex.ext <;> simp

def read := spatial.toContinuousLinearEquiv
def chart : D ≃L[ℝ] TypeIIVertexChart.PageChart :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ V).symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ V))

variable (M : Motion) (F : M.Flags)

theorem mem_region (x : V) : x ∈ W M ↔
    ‖x‖ ≤ M.R ∧ M.r ≤ ‖x.fst‖ ∧ M.r ≤ ‖x-peg‖ ∧ M.r/2 ≤ ‖x-mark‖ := by
  simp only [W, TypeIIPush.Model.region, mem_ofPred_eq,TypeIIPush.Model.clearance,le_min_iff,sub_nonneg]
  rfl

theorem mem_body (p : ℝ × V) : p ∈ Submission.Lib.SurgeryVertex.body true M.r M.R ↔
    p.1 ∈ Icc 0 1 ∧ p.2 ∈ W M := by
  open Submission.Lib.SurgeryVertex in
    change (p ∈ slab _ ∧ _) ↔ _
  rw [mem_region]
  constructor
  · rintro ⟨⟨hs,hR⟩,hc⟩
    exact ⟨hs, mem_closedBall_zero_iff.mp hR,hc .tunnel,hc .peg,hc .mark⟩
  · rintro ⟨hs,hR,ha,hb,hm⟩
    refine ⟨⟨hs,mem_closedBall_zero_iff.mpr hR⟩,?_⟩
    rintro (_|_|_) <;> assumption

def domain : Set (Fin 5 → ℝ) := read ⁻¹' (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ W M))

theorem domain_page : domain M = (read.trans chart) ⁻¹' TypeIIPageCoordinates.page (filled M) := by
  ext x
  exact ⟨fun ⟨ht,hs,hx⟩ ↦ ⟨⟨hs,ht⟩,hx⟩, fun ⟨⟨hs,ht⟩,hx⟩ ↦ ⟨ht,hs,hx⟩⟩

def endpoint (z : ℝ × V) : V := (filled M).vertex.move (z.1,1) z.2

def pos (c : Leaf) (z : D) : V := M.position F z.1 z.2 c

theorem path_pos (c : Leaf) (z : D) : pos M F c z =
    (M.path ((F.controls z.2 c).1,(F.controls z.2 c).2,z.1) z.2).2 := rfl

theorem smooth_pos (c : Leaf) : ContDiff ℝ ∞ (pos M F c) := by
  have hc : ContDiff ℝ ∞ (fun p ↦ F.controls p c) := by
    unfold Submission.Lib.SurgeryVertex.Flags.controls
    exact (contDiff_const.sub ((contDiff_const.sub F.smooth_mark).mul contDiff_const)).prodMk
      (contDiff_const.sub ((contDiff_const.sub F.smooth_peg).mul contDiff_const))
  exact contDiff_snd.comp (M.smooth_path.comp ((((hc.fst.comp contDiff_snd).prodMk
    ((hc.snd.comp contDiff_snd).prodMk contDiff_fst))).prodMk contDiff_snd))

theorem start (c : Leaf) (p : ℝ × V) : pos M F c (0,p) = p.2 :=
  congrArg Prod.snd (M.path_start _ _ _)

theorem finish (c : Leaf) (p : ℝ × V) : pos M F c (1,p) = endpoint M p := by
  simp only [pos, Submission.Lib.SurgeryVertex.Moving.position,Real.smoothTransition.one,
    sub_self, zero_mul, add_zero]
  exact DFunLike.congr_fun (M.common _ _ _) _

theorem seam (c : Leaf) (t : ℝ) (p : ℝ × V) (hs : p.1 ≤ 1/8 ∨ 7/8 ≤ p.1) :
    pos M F c (t,p) = p.2 := congrArg Prod.snd (M.path_seam _ _ _ hs)

theorem smooth_endpoint : ContDiff ℝ ∞ (endpoint M) :=
  (filled M).vertex.smooth.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)

theorem outside (c : Leaf) (z : D) (hs : z.2.1 ∈ Icc (0:ℝ) 1) (hx : z.2.2 ∉ W M) :
    pos M F c z = z.2.2 := by
  rw [path_pos]
  apply congrArg Prod.snd
  by_cases hR : M.R ≤ ‖z.2.2‖
  · exact M.path_far _ _ _ (by linarith [M.positive])
  have hsl : z.2 ∈ Submission.Lib.SurgeryVertex.slab M.R :=
    ⟨hs,mem_closedBall_zero_iff.mpr (le_of_not_ge hR)⟩
  rw [mem_region] at hx
  have hh : ‖z.2.2.fst‖ ≤ M.r ∨ ‖z.2.2-peg‖ ≤ M.r ∨ ‖z.2.2-mark‖ ≤ M.r/2 := by
    by_contra! h
    exact hx ⟨le_of_not_ge hR,h.1.le,h.2.1.le,h.2.2.le⟩
  have ctrl (k : Leaf) (hk : Submission.Lib.SurgeryVertex.clearance true k z.2.2 ≤
      Submission.Lib.SurgeryVertex.radius M.r k) :
      (F.mark z.2,F.peg z.2) = k.bits := (F.germ k z.2 hsl hk).self_of_nhds
  rcases hh with h | h | h
  · have eq := ctrl .tunnel h
    have h' : ‖z.2.2.fst‖ ≤ 2*M.r := by linarith [M.positive]
    have H₀ : F.mark z.2 = 0 := congrArg Prod.fst eq
    have H₁ : F.peg z.2 = 0 := congrArg Prod.snd eq
    cases c <;> simp [Submission.Lib.SurgeryVertex.Flags.controls,Leaf.bits,H₀,H₁]
    · exact M.path_tunnel _ _ h'
    · rw [M.path_common]; exact M.path_tunnel _ _ h'
    · exact M.path_tunnel _ _ h'
  · have eq := ctrl .peg h
    have H : F.peg z.2 = 1 := congrArg Prod.snd eq
    simp [Submission.Lib.SurgeryVertex.Flags.controls,H]
    exact M.path_peg _ _ (by linarith [M.positive] : ‖z.2.2-peg‖ ≤ 2*M.r)
  · have eq := ctrl .mark h
    have H : F.mark z.2 = 1 := congrArg Prod.fst eq
    simp [Submission.Lib.SurgeryVertex.Flags.controls,H]
    exact M.path_mark _ _ (by linarith [M.positive] : ‖z.2.2-mark‖ ≤ M.r)

private theorem avoids_fixed {m b t : ℝ} {p : ℝ × V} {A : Set V}
    (hfix : ∀ y ∈ A, M.path (m,b,t) (p.1,y) = (p.1,y)) (h : p.2 ∉ A) :
    (M.path (m,b,t) p).2 ∉ A := by
  intro hin
  have he := hfix _ hin
  have hs : (p.1,(M.path (m,b,t) p).2) = M.path (m,b,t) p := rfl
  rw [hs] at he
  exact h (congrArg Prod.snd ((M.path (m,b,t)).injective he) ▸ hin)

theorem valid (z : D) (ha : z.2.2.fst ≠ 0) (hp : z.2.2 ≠ peg) (hm : z.2.2 ≠ mark) :
    (pos M F .tunnel z).fst ≠ 0 ∧ pos M F .peg z ≠ peg ∧ pos M F .mark z ≠ mark := by
  simp only [path_pos,Submission.Lib.SurgeryVertex.Flags.controls, Leaf.bits,
    sub_zero,sub_self,mul_zero,mul_one,sub_sub_cancel]
  refine ⟨?_,?_,?_⟩
  · apply avoids_fixed M (A := {v | v.fst = 0}) _ ha
    intro y hy
    have h : ‖y.fst‖ ≤ 2*M.r := by rw [show y.fst = 0 from hy,norm_zero]; linarith [M.positive]
    rcases F.separated z.2 with e | e
    · rw [e,M.path_common]; exact M.path_tunnel _ _ h
    · rw [e]; exact M.path_tunnel _ _ h
  · apply avoids_fixed M (A := {peg}) _ hp
    rintro _ rfl
    exact M.path_peg _ _ (by simp [M.positive.le])
  · apply avoids_fixed M (A := {mark}) _ hm
    rintro _ rfl
    exact M.path_mark _ _ (by simp [M.positive.le])

end
end Submission.Obl.Surgery__movingMeridianMoment.PhysicalPage
