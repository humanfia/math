import Submission.Obl.br3_affine_block_law_closure_rules.NonStripB
import Submission.Obl.br3_affine_block_law_closure_rules.NonStripC
import Submission.Obl.br3_affine_block_law_closure_rules.StripRates
import Submission.Obl.br3_affine_block_law_closure_rules.EndpointAssembly

namespace Submission.Obl.br3_affine_block_law_closure_rules

theorem tied_xz (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    {x q z s σ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (family : TiedFamily x q z s σ) : 0 < x → z < 1 → x + s ≤ z := by
  intro hx0 hzlt
  obtain ⟨S⟩ := family.sequence
  rcases strip_dichotomy S with ⟨t, ht, hstrip⟩ | hNo
  · exact strip_xz H ht hstrip hx1 hz hz1 hs hs1 hσ hσ1 hx0 hzlt
  · exact S.no_strip_xz H hx0 hx1 hz hzlt hs hs1 hNo

theorem tied_zq (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    {x q z s σ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (family : TiedFamily x q z s σ) : z < 1 → q ≤ 2 - s := by
  intro hzlt
  obtain ⟨S⟩ := family.sequence
  rcases strip_dichotomy S with ⟨t, ht, hstrip⟩ | hNo
  · exact strip_zq H ht hstrip hq2 hz hz1 hs hs1 hzlt
  · exact S.no_strip_zq H hq2 hzlt hs hs1 hNo

end Submission.Obl.br3_affine_block_law_closure_rules
