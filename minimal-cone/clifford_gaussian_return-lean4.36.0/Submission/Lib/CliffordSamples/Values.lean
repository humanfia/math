import Submission.Lib.CliffordSamples.Taylor

/-! # Polynomial expressions in finitely many entries at one point -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSamples

abbrev Table := Word → ℝ
abbrev Region := {p : Point // 0 ≤ p.2 ∧ p ≠ 0}

def gradient (a : Table) : X := fun i => a [some i]

def tri (a b c : Table) := contraction (gradient a) (gradient b) (c [none])
  (fun i j => c [some i,some j])

def polynomial (a : Table) := tri a a a

def linearPart (a b : Table) := tri b a a + tri a b a + tri a a b

def normalPart (a : Table) := ∑ i : Idx,
  gradient a i * linearPart a (fun w => a (w ++ [some i]))

def jacobi (a b : Table) :=
  dot (gradient a) (gradient a) * linearPart a b - b [] * normalPart a

variable {H V : Profile} {p : Point}

theorem record_gradient (H : Profile) (p : Point) : gradient (record H p) = gx H p := rfl

theorem record_polynomial (h : ContDiffAt ℝ ∞ H p) :
    polynomial (record H p) = equation 0 H p := (equation_eq h).symm

theorem record_linear (H V : Profile) (p : Point) :
    linearPart (record H p) (record V p) = linear H V p := rfl

theorem append_entry (i : Idx) (H : Profile) (p : Point) :
    (fun w => record H p (w ++ [some i])) = record (dir (space i) H) p := by
  suffices he : ∀ w, partials H (w ++ [some i]) = partials (dir (space i) H) w from
    funext fun w => congrFun (he w) p
  intro w
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.cons_append,partials,partials,ih]

theorem record_normal (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ H q) :
    normalPart (record H p) = R H p := by
  rw [normalPart, R, dir, fderiv_dot, dot_def]
  exact Finset.sum_congr rfl fun i _ => by
    rw [append_entry,record_linear, ← dir_equation h]
    rfl

theorem record_jacobi (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hv : Variation V) (hp : p ≠ 0) :
    jacobi (record H p) (record V p) = 0 ↔
      dot (gx H p) (gx H p) * deriv (fun t : ℝ => equation 0 (H + t • V) p) 0 =
        V p * fderiv ℝ (equation 0 H) p (gx H p, 0) := by
  have h := regular_near hh hp
  rw [jacobi,record_linear,record_normal h,sub_eq_zero,deriv_equation
    h.self_of_nhds (regular_near hv.1 hp).self_of_nhds]
  rfl

section Continuity
variable {T : Type} [TopologicalSpace T] {a b c : T → Table}

theorem continuous_tri (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun t => tri (a t) (b t) (c t)) := by
  delta tri contraction gradient dot
  fun_prop

theorem continuous_polynomial : Continuous polynomial :=
  continuous_tri continuous_id continuous_id continuous_id

theorem continuous_linearPart (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => linearPart (a t) (b t)) :=
  ((continuous_tri hb ha ha).add (continuous_tri ha hb ha)).add (continuous_tri ha ha hb)

theorem continuous_normalPart (ha : Continuous a) :
    Continuous (fun t => normalPart (a t)) := by
  delta normalPart
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun t => fun w : Word => a t (w ++ [some i])) :=
    continuous_pi fun _ => (continuous_apply _).comp ha
  exact ((continuous_apply _).comp ha).mul (continuous_linearPart ha h)

theorem continuous_jacobi (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => jacobi (a t) (b t)) := by
  have h : Continuous (fun t => dot (gradient (a t)) (gradient (a t))) := by
    delta dot gradient
    fun_prop
  exact (h.mul (continuous_linearPart ha hb)).sub (((continuous_apply []).comp hb).mul
    (continuous_normalPart ha))

end Continuity

open Classical in
def angular (x g : X) : X :=
  if x = 0 then g else dot x x • g - dot x g • x

theorem continuous_angular (x : X) : Continuous (angular x) := by
  unfold angular
  split_ifs
  · exact continuous_id
  · delta dot; fun_prop

theorem commute_dot (x y : X) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_diff (x y z : X) : dot x (y-z) = dot x y - dot x z := by
  simp [dot_def, mul_sub, Finset.sum_sub_distrib]

theorem angle_tangent (x g : X) : dot x (angular x g) = 0 := by
  rw [angular]
  split_ifs with h
  · simp [h,dot_def]
  · rw [dot_diff, dot_right,dot_right]
    ring

theorem angle_dot {x g : X} (h : angular x g ≠ 0) : dot (angular x g) g ≠ 0 := by
  intro hz
  apply h
  apply (dot_eq_zero _).mp
  have he : dot (angular x g) x = 0 := (commute_dot _ _).trans (angle_tangent _ _)
  conv => lhs; rhs; rw [angular]
  split_ifs
  · exact hz
  · rw [dot_diff,dot_right,dot_right,he,hz]
    ring

theorem angle_ne {x g v : X} (ht : dot x v = 0) (hv : dot v g ≠ 0) :
    angular x g ≠ 0 := by
  intro he
  have hz : dot v (angular x g) = 0 := by simp [he,dot_def]
  rw [angular] at hz
  split_ifs at hz with hx
  · exact hv hz
  · rw [dot_diff,dot_right,dot_right,commute_dot v x,ht,mul_zero,sub_zero] at hz
    exact mul_ne_zero (mt (dot_eq_zero _).mp hx) hv hz

def margin (p : Point) (a : Table) : ℝ :=
  let u := angular p.1 (gradient a)
  |a []| + dot u u

theorem continuous_margin (p : Point) : Continuous (margin p) := by
  have hg : Continuous gradient := continuous_pi fun _ => continuous_apply _
  have h : Continuous (fun u : X => dot u u) := by delta dot; fun_prop
  exact (continuous_apply []).abs.add (h.comp ((continuous_angular _).comp hg))

theorem margin_pos (h : Admissible H) (ht : Transverse H) (p : Region) :
    0 < margin p.1 (record H p.1) := by
  delta margin
  dsimp only
  rw [record_gradient]
  by_cases hz : H p.1 = 0
  · apply add_pos_of_nonneg_of_pos (abs_nonneg _)
    apply (dot_nonneg _).lt_of_ne
    intro he
    have hn := (dot_eq_zero _).mp he.symm
    by_cases hx : p.1.1 = 0
    · rw [angular,ite_eq_left hx] at hn
      exact (h.regular _ p.2.1 p.2.2 hz).ne' ((dot_eq_zero _).mpr hn)
    obtain ⟨v,hv,hd⟩ := ht _ _ p.2.1 hx hz
    rw [fderiv_dot] at hd
    exact angle_ne hv hd hn
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hz) (dot_nonneg _)

/-- Each of the constraints for sign, regularity, transversality and
the equation is a continuous inequality in the array entries. -/
abbrev Test := Sample ⊕ Region

def base (B : Budget) (A : Data) : Test → ℝ
  | .inl i => error B A i
  | .inr q => max (1 - (B q.1 [] : ℝ) * margin q.1 (A q.1))
      (|polynomial (A q.1)| - (B q.1 [] : ℝ) * |A q.1 []|)

theorem base_cont (B : Budget) (t : Test) : Continuous (fun A => base B A t) := by
  cases t with
  | inl i => exact error_cont B i
  | inr q =>
    exact (continuous_const.sub (continuous_const.mul
      ((continuous_margin q.1).comp (continuous_apply q.1)))).max
      ((continuous_polynomial.comp (continuous_apply q.1)).abs.sub
        (continuous_const.mul (entry _ _).abs))

variable {B : Budget} {A : Data}

theorem base_of_solution (hh : Admissible H) (ht : Transverse H) (he : Solves 0 H) :
    ∃ B, record H ∈ box B ∧ ∀ t, base B (record H) t ≤ 0 := by
  let L : Point → ℝ := fun p => max (1 / margin p (record H p))
    (|polynomial (record H p)| / |H p|)
  have hv : Variation H := ⟨hh.smooth,hh.homog,hh.blocks,hh.odd⟩
  obtain ⟨B,hb,h₁,h₂⟩ := budget_exists hv L
  refine ⟨B,hb,fun t => ?_⟩
  cases t with
  | inl i => exact h₁ i
  | inr q =>
    have h := max_le_iff.mp (h₂ q.1)
    rw [base,max_le_iff,sub_nonpos,sub_nonpos]
    refine ⟨(div_le_iff₀ (margin_pos hh ht q)).mp h.1,?_⟩
    by_cases hz : H q.1 = 0
    · rw [record_polynomial (regular_near hh.smooth q.2.2).self_of_nhds,
        he q.1 q.2.1 q.2.2 hz, abs_zero]
      exact mul_nonneg (B _ _).coe_nonneg (abs_nonneg _)
    · exact (div_le_iff₀ (abs_pos.mpr hz)).mp h.2

theorem tests_of_base (h : ∀ t, base B A t ≤ 0) (i : Sample) : error B A i ≤ 0 :=
  h (.inl i)

theorem conclusions_at_zero (h : ∀ t, base B A t ≤ 0) (q : Region)
    (hz : read A [] q.1 = 0) :
    angular q.1.1 (gx (read A []) q.1) ≠ 0 ∧ equation 0 (read A []) q.1 = 0 := by
  have ht := tests_of_base h
  have hh := signed_of_tests ht
  have hj := record_of_tests ht q.2.2
  have hc := h (.inr q)
  change A q.1 [] = 0 at hz
  rw [base,max_le_iff,sub_nonpos,sub_nonpos,hz,abs_zero,mul_zero] at hc
  refine ⟨?_, ?_⟩
  · intro ha
    have he : margin q.1 (A q.1) = 0 := by
      have hag : angular q.1.1 (gradient (A q.1)) = 0 := by
        rwa [← hj,record_gradient]
      simp [margin,hag,hz,dot_def]
    have h₁ := hc.1
    rw [he,mul_zero] at h₁
    exact one_pos.not_ge h₁
  · rw [← record_polynomial (regular_near hh.1 q.2.2).self_of_nhds,hj]
    exact abs_nonpos_iff.mp hc.2

theorem solution_of_base (h : ∀ t, base B A t ≤ 0)
    {x : X} (hx : x 4 ≠ 0) (hz : A (x,1) [] = 0) :
    Admissible (read A []) ∧ Transverse (read A []) ∧ Solves 0 (read A []) := by
  have hv := signed_of_tests (tests_of_base h)
  refine ⟨⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,⟨x,hz,hx⟩,?_⟩,?_,?_⟩
  · intro p hs hn he
    have ha := (conclusions_at_zero h ⟨p,hs,hn⟩ he).1
    apply (dot_nonneg _).lt_of_ne
    intro hh
    have hd := angle_dot ha
    exact hd (by rw [(dot_eq_zero _).mp hh.symm]; simp [dot_def])
  · intro y s hs hy he
    have hn : (y,s) ≠ (0 : Point) := fun e => hy (congrArg Prod.fst e)
    have ha := (conclusions_at_zero h ⟨(y,s),hs,hn⟩ he).1
    exact ⟨_,angle_tangent _ _, by rw [fderiv_dot]; exact angle_dot ha⟩
  · exact fun p hs hn he => (conclusions_at_zero h ⟨p,hs,hn⟩ he).2

end Submission.Lib.CliffordSamples
