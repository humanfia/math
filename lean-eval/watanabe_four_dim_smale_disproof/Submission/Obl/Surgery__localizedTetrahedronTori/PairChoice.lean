import Mathlib

/-! Choosing a single ambient isotopy for two ordered points. A parameter
equal to one protects the marked ball, the other parameter selects which
of the peg and tunnel is protected. The choice is invariant under exchange. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace PairChoice

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def eitherFlag (f : X → ℝ) (p : X × X) : ℝ := 1 - (1-f p.1)*(1-f p.2)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem eitherFlag_swap (f : X → ℝ) (p : X × X) : eitherFlag f p.swap = eitherFlag f p := by
  simp only [eitherFlag, Prod.fst_swap, Prod.snd_swap, mul_comm]

theorem smooth_eitherFlag {f : X → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (eitherFlag f) :=
  contDiff_const.sub ((contDiff_const.sub (hf.comp contDiff_fst)).mul
    (contDiff_const.sub (hf.comp contDiff_snd)))

/-- The same member of the family acts on both points, including when they
are arbitrarily close. -/
structure Choice (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  path : (ℝ × ℝ × ℝ) → X → X
  smooth : ContDiff ℝ ∞ path.uncurry
  injective : ∀ p, Function.Injective (path p)
  mark : X → ℝ
  peg : X → ℝ
  smooth_mark : ContDiff ℝ ∞ mark
  smooth_peg : ContDiff ℝ ∞ peg
  separated : ∀ x, mark x = 0 ∨ peg x = 0

namespace Choice
variable (F : Choice X)

def controls (t : ℝ) (p : X × X) : ℝ × ℝ × ℝ := (eitherFlag F.mark p,eitherFlag F.peg p,t)

def pair (z : ℝ × X × X) : X × X :=
  (F.path (F.controls z.1 z.2) z.2.1, F.path (F.controls z.1 z.2) z.2.2)

theorem smooth_pair : ContDiff ℝ ∞ F.pair := by
  have hc : ContDiff ℝ ∞ (fun z : ℝ × X × X ↦ F.controls z.1 z.2) :=
    ((smooth_eitherFlag F.smooth_mark).comp contDiff_snd).prodMk
      (((smooth_eitherFlag F.smooth_peg).comp contDiff_snd).prodMk contDiff_fst)
  exact (F.smooth.comp (hc.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    (F.smooth.comp (hc.prodMk (contDiff_snd.comp contDiff_snd)))

theorem pair_swap (t : ℝ) (p : X × X) : F.pair (t,p.swap) = (F.pair (t,p)).swap := by
  simp [pair,controls,eitherFlag_swap]

theorem pair_distinct (t : ℝ) {p : X × X} (h : p.1 ≠ p.2) :
    (F.pair (t,p)).1 ≠ (F.pair (t,p)).2 := (F.injective _).ne h

/-- Four ways for the chosen map to take an individual point to the
prescribed image, independently of its partner. -/
def fixedImage (x v : X) : Prop :=
  (∀ p, F.path p x = v) ∨
  (F.mark x = 1 ∧ ∀ b t, F.path (1,b,t) x = v) ∨
  (F.peg x = 1 ∧ ∀ m t, F.path (m,1,t) x = v) ∨
  (F.mark x = 0 ∧ F.peg x = 0 ∧
    (∀ b t, F.path (0,b,t) x = v) ∧ (∀ m t, F.path (m,0,t) x = v))

abbrev fixedExterior (x : X) := F.fixedImage x x

theorem image_left {x v : X} (hx : F.fixedImage x v) (y : X) (t : ℝ) :
    (F.pair (t,x,y)).1 = v := by
  change F.path (eitherFlag F.mark (x,y), eitherFlag F.peg (x,y),t) x = v
  rcases hx with h | ⟨hm,h⟩ | ⟨hp,h⟩ | ⟨hm,hp,h₀,h₁⟩
  · apply h
  · simpa [eitherFlag,hm] using h (eitherFlag F.peg (x,y)) t
  · simpa [eitherFlag,hp] using h (eitherFlag F.mark (x,y)) t
  · rcases F.separated y with hy | hy
    · simpa [eitherFlag,hm,hp,hy] using h₀ (eitherFlag F.peg (x,y)) t
    · simpa [eitherFlag,hm,hp,hy] using h₁ (eitherFlag F.mark (x,y)) t

theorem image_right {y v : X} (hy : F.fixedImage y v) (x : X) (t : ℝ) :
    (F.pair (t,x,y)).2 = v := by
  exact (congrArg Prod.fst (F.pair_swap t (x,y))).symm.trans (F.image_left hy x t)

theorem fixed_left {x : X} (hx : F.fixedExterior x) (y : X) (t : ℝ) :
    (F.pair (t,x,y)).1 = x := F.image_left hx y t

theorem fixed_right {y : X} (hy : F.fixedExterior y) (x : X) (t : ℝ) :
    (F.pair (t,x,y)).2 = y := by
  have h := F.pair_swap t (x,y)
  exact (congrArg Prod.fst h).symm.trans (F.fixed_left hy x t)

theorem pair_fixed (t : ℝ) {p : X × X}
    (hx : F.fixedExterior p.1) (hy : F.fixedExterior p.2) : F.pair (t,p) = p :=
  Prod.ext (F.fixed_left hx _ _) (F.fixed_right hy _ _)

end Choice
end
end PairChoice
end Submission.Obl.Surgery__localizedTetrahedronTori
