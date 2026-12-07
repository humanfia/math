import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothOver

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set
open scoped ContDiff
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.AmbientFamily, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/AmbientFamily.lean:15-22, lib 73afa41051ce.
structure AmbientFamily (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (q : Y → E) (ρ : E → ℝ) where
  map : A → Y ≃ₜ Y
  zero : ∀ y, map 0 y = y
  continuous : Continuous (fun p : A × Y => map p.1 p.2)
  smooth : ∀ a, SmoothOver q (map a)
  smooth_family : SmoothFamilyOver q (fun a y => map a y)
  level : ∀ a y, ρ (q (map a y)) = 0 ↔ ρ (q y) = 0

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set
open scoped ContDiff
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {Y : Type*} [TopologicalSpace Y]
namespace AmbientFamily
variable {q : Y → E} {ρ : E → ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.AmbientFamily.refl, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/AmbientFamily.lean:27-33, lib 73afa41051ce.
def refl : AmbientFamily A q ρ where
  map := fun _ => Homeomorph.refl Y
  zero := fun _ => rfl
  continuous := continuous_snd
  smooth := fun _ => SmoothOver.refl q
  smooth_family := SmoothFamilyOver.refl q
  level := fun _ _ => Iff.rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.AmbientFamily.trans, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/AmbientFamily.lean:35-41, lib 73afa41051ce.
def trans (F G : AmbientFamily A q ρ) : AmbientFamily A q ρ where
  map := fun a => (F.map a).trans (G.map a)
  zero := fun y => by change G.map 0 (F.map 0 y) = y; rw [F.zero, G.zero]
  continuous := G.continuous.comp (continuous_fst.prodMk F.continuous)
  smooth := fun a => (G.smooth a).comp (F.smooth a) (F.map a).continuous
  smooth_family := G.smooth_family.comp F.smooth_family F.continuous
  level := fun a y => (G.level a (F.map a y)).trans (F.level a y)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.AmbientFamily.precomp, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/AmbientFamily.lean:43-50, lib 73afa41051ce.
def precomp (F : AmbientFamily A q ρ) {k : B → A} (hk : ContDiff ℝ ∞ k) (hk0 : k 0 = 0) :
    AmbientFamily B q ρ where
  map := fun b => F.map (k b)
  zero := fun y => by rw [hk0, F.zero]
  continuous := F.continuous.comp ((hk.continuous.comp continuous_fst).prodMk continuous_snd)
  smooth := fun b => F.smooth (k b)
  smooth_family := F.smooth_family.precomp hk
  level := fun b y => F.level (k b) y

end AmbientFamily
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
