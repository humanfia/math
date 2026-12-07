-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ExtensionDifferential.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionRead

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionDifferential

open ColorBundle DiskReplay DiskReplay.DiskValue ExtensionBasis ExtensionRead
open scoped Classical
noncomputable section

variable {r : Bool} {i : Fin 31} {S : Stage} {H : (DiskMatchingData.stage r i).Valid}
variable (V : S.Attachment) (K : ExtensionPorts.Geometry r i H S)
variable {φ : Color (DiskMatchingData.layout r i).after}
variable (O : ColorBundle (Fin (DiskMatchingData.layout r i).before))

theorem ite_instances {p : Prop} (d e : Decidable p) (x y : ℂ) :
    @ite ℂ p d x y = @ite ℂ p e x y := congrArg (fun k => @ite ℂ p k x y) (Subsingleton.elim d e)

abbrev child (x : (expanded S r i).Fiber φ) := S.chart.fromId x.val.val.val
abbrev word (S : Stage) (j : ℕ) := (S.before.vertex j).matching

theorem old_arrow (z a : (expanded S r i).Fiber φ) :
    (chart r i H).assembly.tensor (reader S.before O).D (ident (leaf S.crossing.negative)) φ
      ((ren V K).fiber φ z) ((ren V K).fiber φ a) =
    ((S.before.incoming (child z).parent).map (fun t => Expansion.fourierContribution S
      (SeamMatrix.castColor K.widths.outer.symm φ) t (word S (child z).parent) (child z).bit
        (child z).bit (child z).label 1 (child a))).sum := by
  rw [fiber V K z,fiber V K a]
  apply SeamRow.tensor (chart r i H) K.widths _ _ (pair V K z) (pair V K a) (child a) _ _ _ _ _
    (K.live (children V.extension a.val).1.1 (child a).bit).chart
    (K.live (children V.extension z.val).1.1 (child z).bit).chart
  · intro ψ hz ha
    rfl
  · intro ψ hz ha
    exact (leaf_id S.crossing ψ ⟨_,hz⟩ ⟨_,ha⟩).trans (ite_instances _ _ _ _)

theorem crossing_arrow (z a : (expanded S r i).Fiber φ) :
    (chart r i H).assembly.tensor (parity (old S r i)) (RawWord.crossing S.crossing.negative).marked.D φ
      ((ren V K).fiber φ z) ((ren V K).fiber φ a) =
      if (child z).bit then Expansion.fourierContribution S (SeamMatrix.castColor K.widths.outer.symm φ)
        ⟨(child z).parent,0,1⟩ (word S (child z).parent) false true (child z).label
          (sign S.before (child z).parent) (child a) else 0 := by
  rw [fiber V K z,fiber V K a]
  split <;> rename_i bit
  · let k : Term := ⟨(child z).parent,0,sign S.before (child z).parent⟩
    let Z := pair V K z
    let A := pair V K a
    have op := SeamRow.tensor (chart r i H) K.widths (parity (old S r i))
      (RawWord.crossing S.crossing.negative).marked.D Z A (child a) (word S (child z).parent)
      false (child z).bit (child z).label [k]
      (K.live (children V.extension a.val).1.1 (child a).bit).chart
      (K.live (children V.extension z.val).1.1 (child z).bit).chart
      (fun ψ hz ha => parity_row K ψ ⟨_,hz⟩ ⟨_,ha⟩)
      (fun ψ hz ha => (leaf_edge S.crossing ψ ⟨_,hz⟩ ⟨_,ha⟩ bit).trans (ite_instances _ _ _ _))
    refine op.trans ?_
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,k,
      Expansion.fourierContribution,Coverage.query,bit,Int.cast_one,one_mul,mul_one]
  · apply SeamRow.tensor_zero (chart r i H) _ _ (pair V K z) (pair V K a) _ _
      (SeamRow.terms [⟨(child z).parent,0,sign S.before (child z).parent⟩] (child a).parent
        (word S (child a).parent) (word S (child z).parent))
    · intro ψ hz ha
      exact parity_row K ψ ⟨_,hz⟩ ⟨_,ha⟩
    · intro ψ hz ha
      exact (CrossingWeights.differential S.crossing.negative ψ ⟨_,hz⟩ ⟨_,ha⟩).trans
        (ite_eq_right (fun e => bit e.2))

theorem differential (P : Pattern (Fin (DiskMatchingData.layout r i).before)) (o : P.State)
    (z a : (expanded S r i).Fiber φ) :
    (reader S.expanded ((Pattern.sew (chart r i H) P (RawWord.crossing S.crossing.negative).shape).orientation
      (o,S.crossing.negative))).D φ z a =
    ((chart r i H).assembly.paste (reader S.before (P.orientation o)) (RawWord.crossing S.crossing.negative).marked
      (Pattern.output (chart r i H) P (RawWord.crossing S.crossing.negative).shape o S.crossing.negative)).D φ ((ren V K).fiber φ z) ((ren V K).fiber φ a) := by
  let ψ := SeamMatrix.castColor K.widths.outer.symm φ
  have numeric := Expansion.Attachment.colored_row S V ψ z.val.val.isLt a.val.val.isLt (fits_at V K a) (fits_at V K z)
  have eq := selected K.widths.outer.symm φ (S.expanded.incoming z.val.val.val) a.val.val.val
    (S.expanded.vertex a.val.val.val).matching (S.expanded.vertex z.val.val.val).matching
  exact eq.symm.trans (numeric.trans (congrArg₂ (· + ·) (old_arrow V K (P.orientation o) z a).symm
    (crossing_arrow V K z a).symm))

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionDifferential
