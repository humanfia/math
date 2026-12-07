-- From this LOT tree, o064/x0166 at 150d5db, MorseLocalPair.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.MorseBall
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.OrbitExcision

/-! The full punctured critical sublevel agrees with the sublevel of its Hessian,
including a product of arbitrary auxiliary parameters. -/

noncomputable section

namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.MorseCongruence

open Set Topology OrbitExcision
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (Z : Type*) [TopologicalSpace Z]

def sub (f : V → ℝ) (a : ℝ) : Set (V × Z) := {p | f p.1 ≤ a}
def core (x : V) : Set (V × Z) := {p | p.1 = x}

/-- Local Morse coordinates compute the relative pair for the entire critical sublevel. -/
theorem morse_pair (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (y : V)
    (crit : fderiv ℝ f y = 0) (reg : (fderiv ℝ (fderiv ℝ f) y).IsInvertible) (n : ℕ) :
    let Q (v : V) := fderiv ℝ (fderiv ℝ f) y v v
    Same (sub Z f (f y)) (sub Z f (f y) \ core Z y) (sub Z Q 0) (sub Z Q 0 \ core Z 0) (n+1) := by
  let Q (v : V) := fderiv ℝ (fderiv ℝ f) y v v
  obtain ⟨r,hr,O,hO,_,e,hf',h0,_⟩ := morse_ball f hf y crit reg
  let D := Metric.ball (0:V) r
  let j : C(D × Z,V × Z) := ⟨fun u => (y+u.1.val,u.2),
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd⟩
  let i : C(D × Z,V × Z) := ⟨fun u => ((e u.1).val,u.2),
    (continuous_subtype_val.comp (e.continuous.comp continuous_fst)).prodMk continuous_snd⟩
  have hj : IsOpenEmbedding j := (((Homeomorph.addLeft y).isOpenEmbedding.comp
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id)
  have hi : IsOpenEmbedding i := (hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).prodMap IsOpenEmbedding.id
  have closed (x : V) : IsClosed (core Z x) := isClosed_eq continuous_fst continuous_const
  let o : D := ⟨0,Metric.mem_ball_self hr⟩
  have h₁ := OrbitExcision.restrict j hj (sub Z f (f y)) (core Z y) (closed y) (by
    rintro ⟨x,z⟩ ⟨_,hx⟩
    exact ⟨(o,z),Prod.ext (by change y+0 = x; simpa using hx.symm) rfl⟩) n
  have h₂ := OrbitExcision.restrict i hi (sub Z Q 0) (core Z 0) (closed 0) (by
    rintro ⟨x,z⟩ ⟨_,hx⟩
    exact ⟨(o,z),Prod.ext (((h0 o).mpr rfl).trans hx.symm) rfl⟩) n
  have he : j ⁻¹' sub Z f (f y) = i ⁻¹' sub Z Q 0 := by
    ext ⟨x,z⟩
    change f (y+x.val) ≤ f y ↔ Q (e x).val ≤ 0
    rw [hf' x]
    dsimp [Q]
    constructor <;> intro h <;> linarith
  have hz : j ⁻¹' core Z y = i ⁻¹' core Z 0 := by
    ext ⟨x,z⟩
    change y+x.val = y ↔ (e x).val = 0
    rw [h0]
    exact add_eq_left
  rw [← he,← hz] at h₂
  exact h₁.trans h₂.symm

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.MorseCongruence
