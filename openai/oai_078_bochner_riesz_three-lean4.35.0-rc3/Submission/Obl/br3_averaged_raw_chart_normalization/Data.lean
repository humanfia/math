import Submission.Obl.br3_averaged_raw_chart_normalization.Richness
import Submission.Obl.br3_rw_local_strip_abc_exclusion.LocalModel

set_option autoImplicit false

namespace Submission.Obl.br3_averaged_raw_chart_normalization

open Finset
open scoped Classical

/-- The raw input, with its actual populations and probability weights. -/
structure RawData (a b g θ t : ℝ) where
  Y : Finset Plane
  P : Finset Plane
  μ : Plane → ℝ
  K : Finset ℕ
  v : ℕ → ℝ
  ω : ℕ → ℝ
  Q : ℕ → Finset Plane
  u : ℝ
  i : ℤ
  hu : |u| ≤ 1
  hYP : Y ⊆ P
  hP : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
  hY : ∀ x ∈ Y, 0 ≤ μ x ∧ coarse t u x = i
  hμsum : (∑ x ∈ Y, μ x) = 1
  hPcap : ∀ j : ℤ,
    (((P.filter (fun x => coarse t u x = j)).image (fine t u)).card : ℝ) ≤ t^(-a-θ)
  hK : ∀ k ∈ K, 0 ≤ ω k ∧ |v k| ≤ 1 ∧ |v k-u| ≤ t ∧
    ∀ x ∈ Q k, |x 0| ≤ 1 ∧ |x 1| ≤ 1
  hωsum : (∑ k ∈ K, ω k) = 1
  hμF : ∀ z R : ℝ, t ≤ R → R ≤ 1 →
    (∑ x ∈ Y.filter (fun x => |x 0-z| ≤ R), μ x) ≤ t^(-θ)*R^b
  hωF : ∀ z R : ℝ, t ≤ R → R ≤ 1 →
    (∑ k ∈ K.filter (fun k => |(u-v k)/t-z| ≤ R), ω k) ≤ t^(-θ)*R^g
  hQcap : ∀ k ∈ K, 0 < ω k → ∀ j : ℤ,
    ((((Q k).filter (fun x => coarse t (v k) x = j)).image (fine t (v k))).card : ℝ) ≤ t^(-a-θ)
  havg : t^θ ≤ ∑ k ∈ K, ω k * ∑ y ∈ Y.filter (rich t u (t^(-a+θ)) P (Q k)), μ y

end Submission.Obl.br3_averaged_raw_chart_normalization
