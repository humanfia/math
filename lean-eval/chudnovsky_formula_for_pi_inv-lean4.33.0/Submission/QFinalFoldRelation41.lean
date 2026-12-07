import Submission.QFinalPowerSpecs41

namespace Submission.Helpers

lemma fold_range_relation {α β : Type*} (m : Nat)
    (arrayStep : α → Nat → α) (codeStep : β → Nat → β)
    (relation : α → β → Prop) (a : α) (b : β)
    (hinit : relation a b)
    (hstep : ∀ i, i < m → ∀ a b, relation a b →
      relation (arrayStep a i) (codeStep b i)) :
    relation ((Array.range m).foldl arrayStep a)
      ((Array.range m).foldl codeStep b) := by
  induction m with
  | zero => simpa
  | succ m ih =>
      have hprefix := ih (fun i hi a b hab =>
        hstep i (by omega) a b hab)
      simpa [Array.range_succ, Array.foldl_append] using
        hstep m (by omega) _ _ hprefix

end Submission.Helpers
