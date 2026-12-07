import Submission.Obl.Surgery__localizedTetrahedronTori.PairChoice
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth selector flags can be held constant on the complete page
opposite a given leaf. The three compact sets may include both the local
hole collars and remote physical pages. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PairChoice
open Set Metric Filter Topology
open scoped ContDiff
noncomputable section

inductive LeafColor where
  | mark | peg | tunnel
  deriving DecidableEq

namespace LeafColor
def bits : LeafColor → ℝ × ℝ
  | .mark => (1,0)
  | .peg => (0,1)
  | .tunnel => (0,0)

def protects : LeafColor → ℝ → ℝ → Prop
  | .mark, m, _ => m = 1
  | .peg, _, b => b = 1
  | .tunnel, m, b => m = 0 ∨ b = 0
end LeafColor

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
structure Flags (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  mark : X → ℝ
  peg : X → ℝ
  smooth_mark : ContDiff ℝ ∞ mark
  smooth_peg : ContDiff ℝ ∞ peg
  compact_mark : HasCompactSupport mark
  compact_peg : HasCompactSupport peg
  separated : ∀ x, mark x = 0 ∨ peg x = 0

namespace Flags
variable (F : Flags X)

def val (x : X) := (F.mark x,F.peg x)
def controls (x y : X) := (eitherFlag F.mark (x,y),eitherFlag F.peg (x,y))

theorem protects {c : LeafColor} {y : X} (hy : F.val y = c.bits) (x : X) :
    c.protects (F.controls x y).1 (F.controls x y).2 := by
  have hm := congrArg Prod.fst hy
  have hp := congrArg Prod.snd hy
  cases c with
  | mark => change F.mark y = 1 at hm; simp [LeafColor.protects,controls,eitherFlag,hm]
  | peg => change F.peg y = 1 at hp; simp [LeafColor.protects,controls,eitherFlag,hp]
  | tunnel =>
    change F.mark y = 0 at hm
    change F.peg y = 0 at hp
    simpa [LeafColor.protects,controls,eitherFlag,hm,hp] using F.separated x

theorem controls_congr (x : X) {y z : X} (h : F.val y = F.val z) :
    F.controls x y = F.controls x z := by
  have hm : F.mark y = F.mark z := congrArg Prod.fst h
  have hp : F.peg y = F.peg z := congrArg Prod.snd h
  simp only [controls,eitherFlag,hm,hp]

theorem exists_colored [FiniteDimensional ℝ X] (S : LeafColor → Set X)
    (hc : ∀ c, IsCompact (S c)) (hd : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    ∃ F : Flags X, ∀ c x, x ∈ S c → F.val =ᶠ[𝓝 x] (fun _ ↦ c.bits) := by
  obtain ⟨f,hf,-,f₀,f₁⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (hc .mark).isClosed (hc .peg).isClosed (hd (show LeafColor.mark ≠ .peg by decide))
  let both := S .mark ∪ S .peg
  have cb : IsCompact both := (hc .mark).union (hc .peg)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0:X)).mp cb.isBounded
  let U := (S .tunnel)ᶜ ∩ ball 0 R
  have hU : IsOpen U := (hc .tunnel).isClosed.isOpen_compl.inter isOpen_ball
  have hb : both ⊆ U := by
    intro x hx
    refine ⟨?_,hR hx⟩
    rcases hx with h | h
    · exact disjoint_left.mp (hd (show LeafColor.mark ≠ .tunnel by decide)) h
    · exact disjoint_left.mp (hd (show LeafColor.peg ≠ .tunnel by decide)) h
  obtain ⟨g,hg,-,gs,g₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU cb.isClosed hb
  let act (x : X) := Real.smoothTransition (3*g x-1)
  let a (x : X) := Real.smoothTransition (2-6*f x)
  let b (x : X) := Real.smoothTransition (6*f x-4)
  have sa : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hf))
  have sb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp ((contDiff_const.mul hf).sub contDiff_const)
  have sg : ContDiff ℝ ∞ act := Real.smoothTransition.contDiff.comp ((contDiff_const.mul hg).sub contDiff_const)
  have cg : HasCompactSupport act := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) R)
    intro x hx
    by_contra h
    have hn : x ∉ Function.support g := by
      rw [gs]
      exact fun h' ↦ h (ball_subset_closedBall h'.2)
    have he : g x = 0 := Function.notMem_support.mp hn
    exact hx (Real.smoothTransition.zero_of_nonpos (by rw [he]; norm_num : 3*g x-1 ≤ 0))
  let F : Flags X := {
    mark x := a x * act x, peg x := b x * act x
    smooth_mark := sa.mul sg, smooth_peg := sb.mul sg, compact_mark := cg.mul_left, compact_peg := cg.mul_left
    separated x := by
      by_cases h : 2-6*f x ≤ 0
      · exact Or.inl (by rw [show a x = 0 from Real.smoothTransition.zero_of_nonpos h,zero_mul])
      · exact Or.inr (by rw [show b x = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]) }
  refine ⟨F,fun c x hx ↦ ?_⟩
  have on (h : x ∈ both) : ∀ᶠ y in 𝓝 x, act y = 1 := by
    have hl : 2/3 < g x := by rw [(g₁ x).mp h]; norm_num
    exact (continuousAt_const.eventually_lt hg.continuous.continuousAt hl).mono fun y hy ↦
      Real.smoothTransition.one_of_one_le (by linarith)
  cases c with
  | mark =>
    have hl : f x < 1/6 := by rw [(f₀ x).mp hx]; norm_num
    filter_upwards [hf.continuous.continuousAt.eventually_lt continuousAt_const hl,on (Or.inl hx)] with y hy hy'
    change (a y*act y,b y*act y) = (1,0)
    rw [hy',show a y = 1 from Real.smoothTransition.one_of_one_le (by linarith),
      show b y = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),one_mul,zero_mul]
  | peg =>
    have hl : 5/6 < f x := by rw [(f₁ x).mp hx]; norm_num
    filter_upwards [continuousAt_const.eventually_lt hf.continuous.continuousAt hl,on (Or.inr hx)] with y hy hy'
    change (a y*act y,b y*act y) = (0,1)
    rw [hy',show a y = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
      show b y = 1 from Real.smoothTransition.one_of_one_le (by linarith),one_mul,zero_mul]
  | tunnel =>
    have ht : x ∉ Function.support g := by rw [gs]; exact fun h ↦ h.1 hx
    have hl : g x < 1/3 := by rw [Function.notMem_support.mp ht]; norm_num
    filter_upwards [hg.continuous.continuousAt.eventually_lt continuousAt_const hl] with y hy
    change (a y*act y,b y*act y) = (0,0)
    simp only [show act y = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

end Flags
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PairChoice
