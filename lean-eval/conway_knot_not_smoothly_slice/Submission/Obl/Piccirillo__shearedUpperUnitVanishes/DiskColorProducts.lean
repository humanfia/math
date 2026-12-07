-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorProducts.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWeights

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorProducts.lean. -/

/-! The finite check implies multiplicativity on every coloring, including those incompatible with the intermediate matching. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

namespace DiskValue

theorem atColor_sound {n : ℕ} (φ : Color n) (a b c d e : ℕ) (r : List (ℕ × ℤ))
    (ok : atColor φ a b c d e r = true) :
    (r.map (fun p => (p.2 : ℂ) * value φ a c p.1)).sum = value φ a b d * value φ b c e := by
  have h := congrArg Weight.value (of_decide_eq_true ok)
  simp only [Weight.reduce_value,Weight.value_mul,Signature.combine_value,signature_at] at h
  exact h

theorem checkTriple_sound {n a b c d e : ℕ} {r : List (ℕ × ℤ)}
    (h : checkTriple n a b c d e r = true) (φ : Color n) :
    (r.map (fun p => (p.2 : ℂ) * value φ a c p.1)).sum = value φ a b d * value φ b c e := by
  obtain ⟨valid,checked⟩ := Bool.and_eq_true_iff.mp h
  cases ha : fits a φ <;> cases hc : fits c φ
  · simp [value,monomial,ha,hc,Weight.value_zero]
  · simp [value,monomial,ha,Weight.value_zero]
  · simp [value,monomial,hc,Weight.value_zero]
  · obtain ⟨z,hz,rfl⟩ := Cover.complete valid φ ha hc
    exact atColor_sound _ _ _ _ _ _ _ (List.all_eq_true.mp checked z (List.mem_range.mpr hz))

end DiskValue
namespace Products

def ValueLaw (s : Stage) (q : Query) (φ : DiskValue.Color s.width) : Prop :=
  let v := fun a b d => DiskValue.value φ (entry s.patterns a) (entry s.patterns b) d
  (q.result.map (fun p => (p.2 : ℂ) * v q.src q.dst p.1)).sum =
    v q.src q.mid q.first * v q.mid q.dst q.second

theorem colorSlot_sound (s : Stage) (i : ℕ) (checked : colorSlot s i = true)
    (h : entry s.slots i ≠ 0) (φ : DiskValue.Color s.width) : ValueLaw s (decode (entry s.slots i)) φ := by
  simp only [colorSlot,h,ite_false] at checked
  exact DiskValue.checkTriple_sound checked φ

end Products

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
