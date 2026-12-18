import Submission.Lib.CliffordSamples
import Submission.Lib.CliffordPolynomial

/-! # Orthogonal symmetries of signed profiles -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStationary

/-- Involutions suffice since each pair of vectors of equal length
in a block is exchanged by a reflection. -/
structure Symm where
  L : X →L[ℝ] X
  iso : ∀ x y, dot (L x) (L y) = dot x y
  inv : ∀ x, L (L x) = x
  sign : ℝ
  sq : sign * sign = 1
  action : ∀ F : Profile, Variation F → ∀ x s, 0 ≤ s → F (L x,s) = sign * F (x,s)

def trivial : Symm where
  L := .id ℝ X
  iso := fun _ _ => rfl
  inv := fun _ => rfl
  sign := 1
  sq := one_mul _
  action := fun _ _ _ _ _ => (one_mul _).symm

def flipMap : X →L[ℝ] X := ContinuousLinearMap.pi
  ![ContinuousLinearMap.proj 2, ContinuousLinearMap.proj 3, ContinuousLinearMap.proj 0,
    ContinuousLinearMap.proj 1, -ContinuousLinearMap.proj 4]

theorem flip_apply (x : X) : flipMap x = swap x := by
  funext i
  delta flipMap swap
  fin_cases i <;> rfl

def flip : Symm where
  L := flipMap
  iso x y := by
    rw [flip_apply,flip_apply]
    delta swap dot
    simp [Fin.sum_univ_succ]
    ring
  inv x := by
    rw [flip_apply,flip_apply]
    delta swap
    funext i
    fin_cases i <;> simp
  sign := -1
  sq := by norm_num
  action F h x s hs := by rw [flip_apply,h.2.2.2 x s hs, neg_one_mul]

theorem pair_reflect (x y u v : ℝ) (h : x^2+y^2 = u^2+v^2) :
    ∃ a b : ℝ, a^2+b^2 = 1 ∧ a*x+b*y = u ∧ b*x-a*y = v := by
  by_cases hn : x^2+y^2 = 0
  · have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    have hu : u = 0 := by nlinarith
    have hv : v = 0 := by nlinarith
    exact ⟨1,0,by simp [hx,hy,hu,hv]⟩
  refine ⟨(x*u-y*v)/(x^2+y^2),(x*v+y*u)/(x^2+y^2),?_,?_,?_⟩
  · field_simp
    linear_combination -(x^2+y^2)*h
  · field_simp; ring
  · field_simp; ring

def reflect (a b c d : ℝ) : X →L[ℝ] X := ContinuousLinearMap.pi
  ![a • ContinuousLinearMap.proj 0 + b • ContinuousLinearMap.proj 1,
    b • ContinuousLinearMap.proj 0 - a • ContinuousLinearMap.proj 1,
    c • ContinuousLinearMap.proj 2 + d • ContinuousLinearMap.proj 3,
    d • ContinuousLinearMap.proj 2 - c • ContinuousLinearMap.proj 3,
    ContinuousLinearMap.proj 4]

theorem reflect_apply (a b c d : ℝ) (x : X) :
    reflect a b c d x =
      ![a*x 0 + b*x 1, b*x 0 - a*x 1, c*x 2 + d*x 3, d*x 2 - c*x 3,x 4] := by
  funext i
  fin_cases i <;> rfl

def mirror (a b c d : ℝ) (h : a^2+b^2 = 1) (k : c^2+d^2 = 1) : Symm where
  L := reflect a b c d
  iso x y := by
    rw [reflect_apply,reflect_apply]
    delta dot
    simp [Fin.sum_univ_succ]
    linear_combination (x 0*y 0+x 1*y 1)*h + (x 2*y 2+x 3*y 3)*k
  inv x := by
    rw [reflect_apply,reflect_apply]
    funext i
    fin_cases i <;> simp
    · linear_combination x 0*h
    · linear_combination x 1*h
    · linear_combination x 2*k
    · linear_combination x 3*k
  sign := 1
  sq := one_mul _
  action F hv x s hs := by
    rw [one_mul]
    apply hv.2.2.1 _ _ _ hs
    rw [reflect_apply]
    delta sameBlocks
    simp
    constructor
    · linear_combination (x 0^2+x 1^2)*h
    · linear_combination (x 2^2+x 3^2)*k

theorem blocks_mirror {x y : X} (h : sameBlocks x y) :
    ∃ S : Symm, S.L x = y ∧ S.sign = 1 := by
  obtain ⟨a,b,h₁,e,f⟩ := pair_reflect _ _ _ _ h.1
  obtain ⟨c,d,h₂,g,i⟩ := pair_reflect _ _ _ _ h.2.1
  refine ⟨mirror a b c d h₁ h₂,?_,rfl⟩
  change reflect a b c d x = y
  rw [reflect_apply,e,f,g,i,h.2.2]
  funext j
  fin_cases j <;> rfl

def move (S : Symm) (a : ℝ) : Point →L[ℝ] Point :=
  (a • S.L.comp (ContinuousLinearMap.fst ℝ X ℝ)).prod
    (a^2 • ContinuousLinearMap.snd ℝ X ℝ)

theorem move_apply (S : Symm) (a : ℝ) (p : Point) :
    move S a p = (a • S.L p.1, a^2 * p.2) := rfl

theorem move_pos (S : Symm) {a : ℝ} (ha : 0 < a) {p : Point} (hp : 0 < p.2) :
    0 < (move S a p).2 := mul_pos (sq_pos_of_pos ha) hp

def Signed (F : Profile) :=
  ∀ S : Symm, ∀ a : ℝ, 0 < a → ∀ p : Point, 0 < p.2 →
    F (move S a p) = a * S.sign * F p

theorem signed {F : Profile} (h : Variation F) : Signed F := by
  intro S a ha p hp
  rw [move_apply,h.2.1 _ _ hp.le a ha,S.action _ h _ _ hp.le,mul_assoc]

theorem signed_variation {F : Profile} (hf : ContDiffOn ℝ ∞ F {0}ᶜ) (hs : Signed F) (hf0 : F 0 = 0) :
    Variation F := by
  have hc (S : Symm) (a : ℝ) (ha : 0 < a) (p : Point) (hp : 0 ≤ p.2) :
      F (move S a p) = a * S.sign * F p := by
    by_cases h : p.2 = 0
    · by_cases h₀ : p = 0
      · subst p
        rw [map_zero,hf0,mul_zero]
      have hm : move S a p ≠ 0 := by
        intro hz
        have he : a • S.L p.1 = 0 := congrArg Prod.fst hz
        have hu := (smul_eq_zero.mp he).resolve_left ha.ne'
        have hx := S.inv p.1
        rw [hu,map_zero] at hx
        exact h₀ (Prod.ext hx.symm h)
      have h₁ := (regular_near hf hm).self_of_nhds.continuousAt.comp (move S a).continuous.continuousAt
      have h₂ := (continuousAt_const (y := a * S.sign)).mul (regular_near hf h₀).self_of_nhds.continuousAt
      let γ := fun t : ℝ => (p.1,t)
      have ht : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
        have ht' : ContinuousAt γ 0 := by dsimp [γ]; fun_prop
        have he : γ 0 = p := Prod.ext rfl h.symm
        rw [← he]
        exact ht'.tendsto.mono_left nhdsWithin_le_nhds
      apply tendsto_nhds_unique_of_eventuallyEq (h₁.tendsto.comp ht) (h₂.tendsto.comp ht)
      filter_upwards [self_mem_nhdsWithin] with t ht' using hs S a ha (γ t) ht'
    · exact hs _ _ ha _ (lt_of_le_of_ne hp (Ne.symm h))
  refine ⟨hf,fun x s h a ha => ?_,fun x y s h he => ?_,fun x s h => ?_⟩
  · simpa only [move_apply, trivial, ContinuousLinearMap.id_apply,mul_one] using
      hc trivial a ha (x,s) h
  · obtain ⟨S,hx,ho⟩ := blocks_mirror he
    simpa only [move_apply,one_smul,one_pow,one_mul,ho,hx] using
      (hc S 1 zero_lt_one (x,s) h).symm
  · simpa only [move_apply,one_smul,one_pow,one_mul,flip,flip_apply,neg_one_mul] using
      hc flip 1 zero_lt_one (x,s) h
